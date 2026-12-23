import Canon.Lemmas.PDG.Morita.Frame
import Canon.Lemmas.PDG.Morita.Ground

/-!
# The functor of equivariant maps

For a matrix frame `D` in `A` and `B` equal to its ground ring, `M ↦ maps M` is a functor
`PDG.MatrixFrame.mapsFunctor` from modules over `A` to modules over `B`. It respects homotopy
(`PDG.MatrixFrame.homotopic_mapsFunctor`); when the rank is invertible it preserves
quasi-isomorphisms (`PDG.MatrixFrame.isQuasiIso_mapsFunctor`), and it reflects them
(`PDG.MatrixFrame.isQuasiIso_of_mapsFunctor`).
-/

noncomputable section

open CategoryTheory Module Finset

namespace PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : Alg k p δ}

/-- The two forms of the homotopy sum. -/
theorem sum_homotopy_apply {M N : Mod A} (h : M.carrier →ₗ[k] N.carrier) (m : M.carrier) :
    (∑ i ∈ range p, (N.d ^ (p - 1 - i)).comp (h.comp (M.d ^ i))) m =
      ∑ i ∈ range p, (N.d ^ i) (h ((M.d ^ (p - 1 - i)) m)) := by
  rw [LinearMap.sum_apply, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  simp [show p - 1 - (p - 1 - i) = i by omega]

namespace MatrixFrame

variable (D : MatrixFrame A)

variable {D} in
/-- A map between spaces of maps from the frame that keeps equivariance, restricted. -/
theorem coe_sum_restrict {M N : Mod A}
    (Φ : (D.U →ₗ[k] M.carrier) →ₗ[k] (D.U →ₗ[k] N.carrier))
    (hΦ : ∀ f ∈ D.maps M, Φ f ∈ D.maps N) (f : D.maps M) :
    ((∑ i ∈ range p, (D.mapsD N ^ i) ((Φ.restrict hΦ) ((D.mapsD M ^ (p - 1 - i)) f)) :
        D.maps N) : D.U →ₗ[k] N.carrier) =
      (∑ i ∈ range p, (D.commD N ^ (p - 1 - i)).comp (Φ.comp (D.commD M ^ i))) f.1 := by
  rw [LinearMap.sum_apply, ← sum_range_reflect, Submodule.coe_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [coe_mapsD_pow, LinearMap.coe_restrict_apply, coe_mapsD_pow,
    show p - 1 - (p - 1 - i) = i by omega]
  rfl

section Average

variable [Invertible (Fintype.card D.ι : k)]

/-- For a frame of invertible rank, the average of the composite with a map `g`: an equivariant map,
equal to the composite with `g` where that is equivariant. -/
def averageComp {M N : Mod A} (g : M.carrier →ₗ[k] N.carrier) :
    (D.U →ₗ[k] M.carrier) →ₗ[k] (D.U →ₗ[k] N.carrier) :=
  (PComplex.averageHom D.j D.basis (⅟(Fintype.card D.ι : k))).comp
    (LinearMap.llcomp k D.U M.carrier N.carrier g)

/-- Its values are equivariant. -/
theorem averageComp_mem {M N : Mod A} (g : M.carrier →ₗ[k] N.carrier) :
    ∀ f ∈ D.maps M, D.averageComp g f ∈ D.maps N :=
  fun _ _ => PComplex.averageHom_equivariant D.j D.basis _ _

/-- It is the composite with the map where that is equivariant. -/
theorem averageComp_eq_comp {M N : Mod A} {g : M.carrier →ₗ[k] N.carrier}
    {f : D.U →ₗ[k] M.carrier} (h : g.comp f ∈ D.maps N) : D.averageComp g f = g.comp f :=
  PComplex.averageHom_eq_self D.j D.basis (invOf_mul_self _) h

/-- It changes degrees as the map does. -/
theorem averageComp_mem_grading {M N : Mod A} {g : M.carrier →ₗ[k] N.carrier} {t : ℤ}
    (hg : ∀ i, ∀ m ∈ M.grading i, g m ∈ N.grading (i + t)) {n : ℤ} {f : D.maps M}
    (hf : f ∈ D.mapsGrading M n) :
    (D.averageComp g).restrict (D.averageComp_mem g) f ∈ D.mapsGrading N (n + t) := by
  refine (D.mem_mapsGrading N).2 fun l => ?_
  rw [LinearMap.coe_restrict_apply, averageComp, LinearMap.comp_apply,
    PComplex.averageHom_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
  have := N.smul_mem (D.j_mem l i) (hg _ _ ((D.mem_mapsGrading M).1 hf i))
  rwa [show D.deg l - D.deg i + (D.deg i + n + t) = D.deg l + (n + t) by ring] at this

end Average

variable (hB : Function.Bijective (algebraMap k B.carrier)) [Fact p.Prime] [CharP k p]

/-- The equivariant maps as a module over `B`. -/
def mapsMod (M : Mod A) : Mod B :=
  letI : _root_.Module B.carrier (D.maps M) :=
    _root_.Module.compHom _ (Ground.inverse hB).toRingHom
  haveI : IsScalarTower k B.carrier (D.maps M) := ⟨fun c b f => by
    change Ground.inverse hB (c • b) • f = c • Ground.inverse hB b • f
    rw [Algebra.smul_def, map_mul, Ground.inverse_algebraMap, mul_smul]⟩
  { carrier := D.maps M
    grading := D.mapsGrading M
    d := D.mapsD M
    isInternal := D.isInternal_mapsGrading M
    smul_mem := fun _ _ _ _ ha hm => Ground.smul_mem hB (D.mapsGrading M) ha hm
    map_mem := fun _ _ hf => D.mapsD_mem M hf
    leibniz := fun b f => by
      obtain ⟨c, rfl⟩ := hB.2 b
      rw [Ground.d_eq_zero hB, zero_smul, zero_add, algebraMap_smul, algebraMap_smul, map_smul]
    pow_eq_zero := D.mapsD_pow M }

/-- Composition with a morphism of modules, on equivariant maps. -/
def mapsComp {M N : Mod A} (φ : M ⟶ N) : D.maps M →ₗ[k] D.maps N :=
  (LinearMap.llcomp k D.U M.carrier N.carrier (Mod.Hom.base φ)).restrict fun f hf e w => by
    simp [hf e w]

/-- The functor of equivariant maps from the frame. -/
def mapsFunctor : Mod A ⥤ Mod B where
  obj M := D.mapsMod hB M
  map {M N} φ :=
    { toLinearMap := Ground.toLinear hB (M := (D.mapsMod hB M).carrier)
        (N := (D.mapsMod hB N).carrier) (D.mapsComp φ)
      map_mem := fun _ f hf => (D.mem_mapsGrading N).2 fun l =>
        φ.map_mem _ _ ((D.mem_mapsGrading M).1 hf l)
      map_d := fun f => Subtype.ext <| LinearMap.ext fun w => by
        change φ.toLinearMap (M.d (f.1 w) - f.1 (D.dU w)) =
          N.d (φ.toLinearMap (f.1 w)) - φ.toLinearMap (f.1 (D.dU w))
        rw [map_sub, φ.map_d] }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor respects homotopy. -/
theorem homotopic_mapsFunctor {M N : Mod A} {f g : M ⟶ N} (h : homotopic A f g) :
    homotopic B ((D.mapsFunctor hB).map f) ((D.mapsFunctor hB).map g) := by
  obtain ⟨a, ha, ha'⟩ := h
  refine Ground.isNullHomotopic hB ?_
  have hΦ : ∀ φ ∈ D.maps M,
      LinearMap.llcomp k D.U M.carrier N.carrier (a.restrictScalars k) φ ∈ D.maps N :=
    fun φ hφ e w => by simp [hφ e w]
  refine ⟨(LinearMap.llcomp k D.U M.carrier N.carrier (a.restrictScalars k)).restrict hΦ,
    fun n φ hφ => (D.mem_mapsGrading N).2 fun l => ?_, fun φ => Subtype.ext ?_⟩
  · have := ha _ _ ((D.mem_mapsGrading M).1 hφ l)
    rwa [add_sub_assoc] at this
  · have hp : p.Prime := Fact.out
    refine Eq.trans ?_ (coe_sum_restrict _ hΦ φ).symm
    refine Eq.trans ?_ (LinearMap.congr_fun (PComplex.llcomp_sum_homotopy D.dU M.d N.d hp
      (CharP.cast_eq_zero k p) (a.restrictScalars k)) φ.1)
    refine LinearMap.ext fun w => ?_
    rw [LinearMap.llcomp_apply, sum_homotopy_apply]
    exact ha' (φ.1 w)

/-- The functor preserves quasi-isomorphisms when the rank is invertible. -/
theorem isQuasiIso_mapsFunctor (hcard : (Fintype.card D.ι : k) ≠ 0) {M N : Mod A} {f : M ⟶ N}
    (hf : IsQuasiIso f) : IsQuasiIso ((D.mapsFunctor hB).map f) := by
  obtain ⟨g, hg, hgd, ⟨a, ha, ha'⟩, ⟨a', hb, hb'⟩⟩ := hf
  have hp : p.Prime := Fact.out
  have hpk : (p : k) = 0 := CharP.cast_eq_zero k p
  let _ : Invertible (Fintype.card D.ι : k) := invertibleOfNonzero hcard
  have hc : ⅟(Fintype.card D.ι : k) * (Fintype.card D.ι : k) = 1 := invOf_mul_self _
  have hg0 : ∀ i, ∀ n ∈ N.grading i, g n ∈ M.grading (i + 0) := fun i n hn => by
    simpa using hg i n hn
  refine ⟨(D.averageComp g).restrict (D.averageComp_mem g),
    fun n φ hφ => by
      have := D.averageComp_mem_grading hg0 hφ
      rwa [add_zero] at this,
    fun φ => Subtype.ext ?_, ?_, ?_⟩
  · change D.averageComp g (N.d.comp φ.1 - φ.1.comp D.dU) =
      M.d.comp (D.averageComp g φ.1) - (D.averageComp g φ.1).comp D.dU
    rw [averageComp, LinearMap.comp_apply, LinearMap.comp_apply,
      ← PComplex.averageHom_commutator D.j D.basis (D.leibniz_units M)]
    refine congrArg _ (LinearMap.ext fun w => ?_)
    simp [hgd]
  · refine ⟨(D.averageComp a).restrict (D.averageComp_mem a), fun n φ hφ => ?_,
      fun φ => Subtype.ext ?_⟩
    · have := D.averageComp_mem_grading (g := a) (t := -(((p : ℤ) - 1) * δ))
        (fun i m hm => sub_eq_add_neg i _ ▸ ha i m hm) hφ
      rwa [← sub_eq_add_neg] at this
    · refine Eq.trans ?_ (coe_sum_restrict _ (D.averageComp_mem a) φ).symm
      refine Eq.trans ?_ (LinearMap.congr_fun (PComplex.averageHom_sum_homotopy D.j D.basis hp hpk
        (D.leibniz_units M) _ a) φ.1)
      change D.averageComp g ((Mod.Hom.base f).comp φ.1) - φ.1 = _
      have hS : (∑ i ∈ range p, (M.d ^ (p - 1 - i)).comp (a.comp (M.d ^ i))).comp φ.1 =
          g.comp ((Mod.Hom.base f).comp φ.1) - φ.1 := LinearMap.ext fun w => by
        rw [LinearMap.comp_apply, sum_homotopy_apply]
        simpa using (ha' (φ.1 w)).symm
      rw [averageComp, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.llcomp_apply',
        LinearMap.llcomp_apply', hS, map_sub, PComplex.averageHom_eq_self D.j D.basis hc φ.2]
  · refine ⟨(D.averageComp a').restrict (D.averageComp_mem a'), fun n φ hφ => ?_,
      fun φ => Subtype.ext ?_⟩
    · have := D.averageComp_mem_grading (g := a') (t := -(((p : ℤ) - 1) * δ))
        (fun i m hm => sub_eq_add_neg i _ ▸ hb i m hm) hφ
      rwa [← sub_eq_add_neg] at this
    · refine Eq.trans ?_ (coe_sum_restrict _ (D.averageComp_mem a') φ).symm
      refine Eq.trans ?_ (LinearMap.congr_fun (PComplex.averageHom_sum_homotopy D.j D.basis hp hpk
        (D.leibniz_units N) _ a') φ.1)
      change (Mod.Hom.base f).comp (D.averageComp g φ.1) - φ.1 = _
      have hS : (∑ i ∈ range p, (N.d ^ (p - 1 - i)).comp (a'.comp (N.d ^ i))).comp φ.1 =
          (Mod.Hom.base f).comp (g.comp φ.1) - φ.1 := LinearMap.ext fun w => by
        rw [LinearMap.comp_apply, sum_homotopy_apply]
        simpa using (hb' (φ.1 w)).symm
      rw [averageComp, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.llcomp_apply',
        LinearMap.llcomp_apply', hS, map_sub, PComplex.averageHom_eq_self D.j D.basis hc φ.2,
        PComplex.averageHom_comp D.j D.basis _ (g := Mod.Hom.base f)
          (fun a m => f.toLinearMap.map_smul a m)]

section Reflect

/-- The differential of a module on the families of equivariant maps that evaluate to it. -/
def familyD (M : Mod A) : (D.ι → D.maps M) →ₗ[k] (D.ι → D.maps M) :=
  (D.mapsD M).compLeft D.ι +
    LinearMap.pi fun l => ∑ i, D.basis.repr (D.dU (D.basis i)) l • LinearMap.proj i

omit [Fact p.Prime] [CharP k p] in
/-- The value of the differential on families. -/
theorem familyD_apply (M : Mod A) (F : D.ι → D.maps M) (l : D.ι) :
    D.familyD M F l = D.mapsD M (F l) + ∑ i, D.basis.repr (D.dU (D.basis i)) l • F i := by
  simp [familyD]

omit [Fact p.Prime] [CharP k p] in
/-- Evaluation takes the differential on families to that of the module. -/
theorem evalEquiv_familyD_pow (M : Mod A) (i : ℕ) (F : D.ι → D.maps M) :
    PComplex.evalEquiv D.j D.basis ((D.familyD M ^ i) F) =
      (M.d ^ i) (PComplex.evalEquiv D.j D.basis F) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih,
      PComplex.evalEquiv_differential D.j D.basis (D.leibniz_units M)]
    exact congrArg _ (funext fun l => D.familyD_apply M _ l)

omit [Fact p.Prime] [CharP k p] in
/-- A map of equivariant maps, on the modules they evaluate to. -/
def unfoldMap {M N : Mod A} (g : D.maps M →ₗ[k] D.maps N) : M.carrier →ₗ[k] N.carrier :=
  (PComplex.evalEquiv D.j D.basis).toLinearMap.comp
    ((g.compLeft D.ι).comp (PComplex.evalEquiv D.j D.basis).symm.toLinearMap)

omit [Fact p.Prime] [CharP k p] in
/-- The unfolded map on an evaluation. -/
theorem unfoldMap_evalEquiv {M N : Mod A} (g : D.maps M →ₗ[k] D.maps N)
    (F : D.ι → D.maps M) :
    D.unfoldMap g (PComplex.evalEquiv D.j D.basis F) =
      PComplex.evalEquiv D.j D.basis (g.compLeft D.ι F) := by
  simp [unfoldMap]

omit [Fact p.Prime] [CharP k p] in
/-- The unfolded map changes degrees as the map does. -/
theorem unfoldMap_mem {M N : Mod A} {g : D.maps M →ₗ[k] D.maps N} {t : ℤ}
    (hg : ∀ i, ∀ f ∈ D.mapsGrading M i, g f ∈ D.mapsGrading N (i + t)) {n : ℤ}
    {m : M.carrier}
    (hm : m ∈ M.grading n) : D.unfoldMap g m ∈ N.grading (n + t) := by
  rw [unfoldMap, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, D.evalEquiv_symm_apply, PComplex.evalEquiv_apply]
  refine Submodule.sum_mem _ fun l _ => ?_
  have := (D.mem_mapsGrading N).1 (hg _ _ (D.toMaps_mem M l hm)) l
  rwa [show D.deg l + (n - D.deg l + t) = n + t by ring] at this

/-- A homotopy of equivariant maps unfolds to one of modules. -/
theorem isNullHomotopic_unfoldMap {M N : Mod A} (g : D.maps M →ₗ[k] D.maps N)
    (hg : IsNullHomotopic k (M := D.mapsMod hB M) (N := D.mapsMod hB N) fun f => g f) :
    IsNullHomotopic k (M := M) (N := N) fun m => D.unfoldMap g m := by
  obtain ⟨h, hh, hh'⟩ : ∃ h : D.maps M →ₗ[k] D.maps N,
      (∀ i, ∀ f ∈ D.mapsGrading M i, h f ∈ D.mapsGrading N (i - ((p : ℤ) - 1) * δ)) ∧
        ∀ f, g f = ∑ i ∈ range p, (D.mapsD N ^ i) (h ((D.mapsD M ^ (p - 1 - i)) f)) := hg
  have hp : p.Prime := Fact.out
  refine ⟨D.unfoldMap h, fun n m hm => ?_, fun m => ?_⟩
  · exact sub_eq_add_neg n _ ▸ D.unfoldMap_mem (g := h) (t := -(((p : ℤ) - 1) * δ))
      (fun i f hf => sub_eq_add_neg i _ ▸ hh i f hf) hm
  · obtain ⟨F, rfl⟩ := (PComplex.evalEquiv D.j D.basis).surjective m
    simp only [← evalEquiv_familyD_pow, unfoldMap_evalEquiv]
    rw [← map_sum]
    refine congrArg _ ?_
    have key := LinearMap.congr_fun (PComplex.sum_homotopy_pi hp (CharP.cast_eq_zero k p)
      (D.mapsD M) (D.mapsD N) (fun i l => D.basis.repr (D.dU (D.basis i)) l) (D.familyD M)
      (D.familyD_apply M) (D.familyD N) (D.familyD_apply N) h) F
    refine Eq.trans (funext fun l => (hh' (F l)).trans (sum_homotopy_apply (M := D.mapsMod hB M)
      (N := D.mapsMod hB N) h (F l)).symm) (key.trans ?_)
    rw [LinearMap.sum_apply, ← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    simp [show p - 1 - (p - 1 - i) = i by omega]

/-- The functor reflects quasi-isomorphisms. -/
theorem isQuasiIso_of_mapsFunctor {M N : Mod A} {f : M ⟶ N}
    (hf : IsQuasiIso ((D.mapsFunctor hB).map f)) : IsQuasiIso f := by
  obtain ⟨g, hg, hgd, h₁, h₂⟩ : ∃ g : D.maps N →ₗ[k] D.maps M,
      (∀ i, ∀ φ ∈ D.mapsGrading N i, g φ ∈ D.mapsGrading M (i + 0)) ∧
      (∀ φ, g (D.mapsD N φ) = D.mapsD M (g φ)) ∧
      IsNullHomotopic k (M := D.mapsMod hB M) (N := D.mapsMod hB M)
        (fun φ => (g.comp (D.mapsComp f) - LinearMap.id : D.maps M →ₗ[k] D.maps M) φ) ∧
      IsNullHomotopic k (M := D.mapsMod hB N) (N := D.mapsMod hB N)
        (fun φ => ((D.mapsComp f).comp g - LinearMap.id : D.maps N →ₗ[k] D.maps N) φ) := by
    obtain ⟨g, hg, hgd, h₁, h₂⟩ := hf
    exact ⟨g, fun i φ hφ => (add_zero i).symm ▸ hg i φ hφ, hgd, h₁.congr fun _ => rfl,
      h₂.congr fun _ => rfl⟩
  have hfF (F : D.ι → D.maps M) : f.toLinearMap (PComplex.evalEquiv D.j D.basis F) =
      PComplex.evalEquiv D.j D.basis ((D.mapsComp f).compLeft D.ι F) := by
    simp only [PComplex.evalEquiv_apply, map_sum]
    rfl
  refine ⟨D.unfoldMap g, fun n m hm => ?_, fun m => ?_, ?_, ?_⟩
  · have := D.unfoldMap_mem hg hm
    rwa [add_zero] at this
  · obtain ⟨F, rfl⟩ := (PComplex.evalEquiv D.j D.basis).surjective m
    rw [← pow_one N.d, ← pow_one M.d, ← evalEquiv_familyD_pow, unfoldMap_evalEquiv,
      unfoldMap_evalEquiv, ← evalEquiv_familyD_pow, pow_one, pow_one]
    refine congrArg _ (funext fun l => ?_)
    simp only [LinearMap.compLeft_apply, Function.comp_apply, familyD_apply, map_add, map_sum,
      map_smul]
    exact congrArg (fun a => a + _) (hgd (F l))
  · refine (D.isNullHomotopic_unfoldMap hB (g.comp (D.mapsComp f) - LinearMap.id) h₁).congr
      fun m => ?_
    obtain ⟨F, rfl⟩ := (PComplex.evalEquiv D.j D.basis).surjective m
    rw [unfoldMap_evalEquiv, hfF, unfoldMap_evalEquiv, ← map_sub]
    rfl
  · refine (D.isNullHomotopic_unfoldMap hB ((D.mapsComp f).comp g - LinearMap.id) h₂).congr
      fun m => ?_
    obtain ⟨F, rfl⟩ := (PComplex.evalEquiv D.j D.basis).surjective m
    rw [unfoldMap_evalEquiv, unfoldMap_evalEquiv, hfF, ← map_sub]
    rfl

end Reflect

end MatrixFrame

end PDG
