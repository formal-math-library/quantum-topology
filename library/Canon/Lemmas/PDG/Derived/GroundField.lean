import Canon.Lemmas.PDG.Derived.Compact
import Canon.Lemmas.PDG.Derived.Coproducts
import Canon.Lemmas.PDG.Derived.Fractions
import Canon.Lemmas.PDG.Derived.Kernel
import Canon.Lemmas.PDG.FiniteCore
import Canon.Lemmas.PDG.Morita.Ground
import Mathlib.CategoryTheory.Localization.Equivalence

/-!
# The derived category of a ground field

Over a p-DG algebra that is its ground field a quasi-isomorphism is invertible up to homotopy
(`PDG.Ground.isIso_map`), so the derived category is the homotopy category of graded
`p`-complexes (`PDG.Ground.isEquivalence_derivedQ`). There an object is compact exactly when it
is isomorphic to a finite-dimensional one (`PDG.Ground.isCompact_iff`): a finitely generated
module is compact in every homotopy category (`PDG.isCompact_toHomotopy`), and the identity of a
compact `p`-complex is a map of finite rank up to homotopy, so the finite core carries it.
-/

noncomputable section

open CategoryTheory Limits DirectSum Finset

namespace PDG

universe u

section General

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ}

open scoped Classical in
/-- A finitely generated module is compact in the homotopy category. -/
theorem isCompact_toHomotopy (M : Mod A) [Module.Finite A.carrier M.carrier] :
    IsCompact.{u} ((toHomotopy A).obj M) := by
  intro ι Z c hc f
  obtain ⟨Y, rfl⟩ : ∃ Y : ι → Mod A, (fun i => (toHomotopy A).obj (Y i)) = Z :=
    ⟨fun i => (Z i).as, rfl⟩
  let e : c.pt ≅ (toHomotopy A).obj (Mod.sum Y) :=
    hc.coconePointUniqueUpToIso (isColimitSumCofan Y)
  have he : ∀ i, c.inj i ≫ e.hom = (toHomotopy A).map (Mod.sumι Y i) := fun i =>
    IsColimit.comp_coconePointUniqueUpToIso_hom hc (isColimitSumCofan Y) (Discrete.mk i)
  obtain ⟨f₀, hf₀⟩ := (toHomotopy A).map_surjective (f ≫ e.hom)
  obtain ⟨G, hG⟩ := (Module.Finite.fg_top (R := A.carrier) (M := M.carrier))
  let s : Finset ι := G.biUnion fun m => DFinsupp.support (f₀.toLinearMap m)
  let π : Mod.sum Y ⟶ Mod.sum fun i : s => Y i :=
    Mod.sumDesc fun i => if h : i ∈ s then Mod.sumι (fun i : s => Y i) ⟨i, h⟩ else 0
  let inc : (Mod.sum fun i : s => Y i) ⟶ Mod.sum Y := Mod.sumDesc fun i : s => Mod.sumι Y i
  have hπ : ∀ x : (Mod.sum Y).carrier, DFinsupp.support x ⊆ s →
      inc.toLinearMap (π.toLinearMap x) = x := by
    intro x hx
    conv_lhs => rw [← DirectSum.sum_support_of x]
    conv_rhs => rw [← DirectSum.sum_support_of x]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← DirectSum.lof_eq_of A.carrier]
    change ((Mod.sumι Y i ≫ π) ≫ inc).toLinearMap (x i) = _
    rw [Mod.sumι_desc, dif_pos (hx hi), Mod.sumι_desc]
    rfl
  have hf : f₀ ≫ π ≫ inc = f₀ := by
    refine Mod.Hom.ext (LinearMap.ext_on hG fun m hm => ?_)
    exact hπ _ fun i hi => Finset.mem_biUnion.2 ⟨m, hm, hi⟩
  refine ⟨s, _, isColimitSumCofan (fun i : s => Y i), (toHomotopy A).map (f₀ ≫ π), ?_⟩
  refine (cancel_mono e.hom).1 ((Category.assoc _ _ _).trans ?_)
  have hinc : Cofan.IsColimit.desc (isColimitSumCofan fun i : s => Y i) (fun i => c.inj i) ≫
      e.hom = (toHomotopy A).map inc := by
    refine Cofan.IsColimit.hom_ext (isColimitSumCofan fun i : s => Y i) _ _ fun i => ?_
    rw [← Category.assoc, Cofan.IsColimit.fac, he]
    exact ((congrArg (toHomotopy A).map (Mod.sumι_desc _ i)).symm.trans
      ((toHomotopy A).map_comp (Mod.sumι (fun i : s => Y i) i) inc))
  refine (congrArg ((toHomotopy A).map (f₀ ≫ π) ≫ ·) hinc).trans ?_
  exact ((toHomotopy A).map_comp (f₀ ≫ π) inc).symm.trans
    ((congrArg (toHomotopy A).map ((Category.assoc _ _ _).trans hf)).trans hf₀)

end General

namespace Ground

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A : Alg k p δ}
  (hA : Function.Bijective (algebraMap k A.carrier))

include hA in
/-- A quasi-isomorphism is invertible in the homotopy category. -/
theorem isIso_map {M N : Mod A} {f : M ⟶ N} (hf : IsQuasiIso f) :
    IsIso ((toHomotopy A).map f) := by
  obtain ⟨g, hg, hgd, hgf, hfg⟩ := hf
  let g' : N ⟶ M := ⟨toLinear hA g, hg, hgd⟩
  refine ⟨(toHomotopy A).map g', ?_, ?_⟩
  · rw [← Functor.map_comp, ← (toHomotopy A).map_id, functor_map_eq_iff]
    exact isNullHomotopic hA hgf
  · rw [← Functor.map_comp, ← (toHomotopy A).map_id, functor_map_eq_iff]
    exact isNullHomotopic hA hfg

include hA in
/-- The quasi-isomorphisms are isomorphisms of the homotopy category. -/
theorem quasiIso_le_isomorphisms :
    quasiIso A ≤ MorphismProperty.isomorphisms (HomotopyCategory A) := by
  rintro X Y φ ⟨f, hf, rfl⟩
  exact isIso_map hA hf

include hA in
/-- The derived category is the homotopy category. -/
theorem isEquivalence_derivedQ : (derivedQ A).IsEquivalence := by
  have := Functor.IsLocalization.for_id (quasiIso A) (quasiIso_le_isomorphisms hA)
  let E := Localization.equivalenceFromModel (𝟭 (HomotopyCategory A)) (quasiIso A)
  have : E.inverse.IsEquivalence := E.isEquivalence_inverse
  exact Functor.isEquivalence_of_iso (F := E.inverse) ((Functor.leftUnitor _).symm ≪≫
    Localization.compEquivalenceFromModelInverseIso (𝟭 (HomotopyCategory A)) (quasiIso A))

include hA in
/-- Modules isomorphic in the derived category are homotopy equivalent. -/
theorem nonempty_iso_of_toDerived_iso {M N : Mod A} (e : toDerived M ≅ toDerived N) :
    Nonempty ((toHomotopy A).obj M ≅ (toHomotopy A).obj N) :=
  have := isEquivalence_derivedQ hA
  ⟨(derivedQ A).preimageIso e⟩

include hA in
/-- The identity of a compact `p`-complex is a map of finite rank up to homotopy. -/
theorem exists_finrank_homotopic (M : Mod A) (h : IsCompact.{u} ((toHomotopy A).obj M)) :
    ∃ f : M ⟶ M, (toHomotopy A).map f = 𝟙 _ ∧
      FiniteDimensional k (LinearMap.range (Mod.Hom.base f)) := by
  classical
  let dM := M.isInternal.chooseDecomposition
  obtain ⟨ι, a, e, v, b, hv, hb⟩ :=
    PComplex.exists_string_basis M.grading M.map_mem M.pow_eq_zero
  have hbd : ∀ x, b x ∈ M.grading (e x.1 + (x.2 : ℕ) * δ) := fun x =>
    hb x ▸ PComplex.pow_mem M.map_mem _ (hv x.1).1
  have hmem : ∀ (s : Set ι) n, ∀ m ∈ M.grading n, PComplex.stringProj b s m ∈ M.grading n := by
    intro s n m hm
    rw [PComplex.piece_eq_span b _ hbd n] at hm
    refine (Submodule.span_le (p := (M.grading n).comap (PComplex.stringProj b s))).mpr ?_ hm
    rintro _ ⟨x, rfl, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, PComplex.stringProj_basis]
    split_ifs
    · exact hbd x
    · exact zero_mem _
  let q : ι → (M ⟶ M) := fun t => ⟨toLinear hA (PComplex.stringProj b {t}), hmem _,
    fun m => LinearMap.congr_fun
      (PComplex.stringProj_comm b (fun t => (hv t).2.2) hb {t}) m⟩
  let Y : ι → Mod A := fun _ => M
  let Φ₀ : M.carrier →ₗ[k] (Mod.sum Y).carrier :=
    b.constr k fun x => lof k ι (fun i => (Y i).carrier) x.1 (b x)
  have hΦd : ∀ m, Φ₀ (M.d m) = (Mod.sum Y).d (Φ₀ m) := by
    intro m
    suffices Φ₀ ∘ₗ M.d = (Mod.sum Y).d ∘ₗ Φ₀ from LinearMap.congr_fun this m
    refine b.ext fun x => ?_
    obtain ⟨t, j⟩ := x
    have hd : Φ₀ (M.d (b ⟨t, j⟩)) = lof k ι (fun i => (Y i).carrier) t (M.d (b ⟨t, j⟩)) := by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with hj | hj
      · have h' : M.d (b ⟨t, j⟩) = b ⟨t, ⟨j + 1, by omega⟩⟩ := by simp [hb, pow_succ']
        rw [h', show Φ₀ (b ⟨t, ⟨j + 1, by omega⟩⟩) = _ from Module.Basis.constr_basis _ _ _ _]
      · have h' : M.d (b ⟨t, j⟩) = 0 := by
          rw [hb, ← Module.End.mul_apply, ← pow_succ', hj]
          exact (hv t).2.2
        rw [h', map_zero, map_zero]
    simp only [LinearMap.comp_apply, hd, Φ₀, Module.Basis.constr_basis]
    exact (Mod.sumD_pow_lof Y 1 t _).symm
  let Φ : M ⟶ Mod.sum Y := ⟨toLinear hA Φ₀, fun n m hm => by
    rw [PComplex.piece_eq_span b _ hbd n] at hm
    refine (Submodule.span_le (p := ((Mod.sum Y).grading n).comap Φ₀)).mpr ?_ hm
    rintro _ ⟨x, rfl, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    simp only [Φ₀, Module.Basis.constr_basis]
    exact Mod.lof_mem_sumGrading Y (hbd x), hΦd⟩
  have hΦq : Φ ≫ Mod.sumDesc q = 𝟙 M := by
    refine Mod.hom_ext fun m => ?_
    suffices (Mod.Hom.base (Mod.sumDesc q)).comp Φ₀ = LinearMap.id from
      LinearMap.congr_fun this m
    refine b.ext fun x => ?_
    simp only [Φ₀, LinearMap.comp_apply, Module.Basis.constr_basis, LinearMap.id_apply]
    refine (LinearMap.congr_fun (congrArg Mod.Hom.toLinearMap (Mod.sumι_desc q x.1)) (b x)).trans ?_
    change PComplex.stringProj b {x.1} (b x) = b x
    simp [PComplex.stringProj_basis]
  obtain ⟨s, c', hc', g, hg⟩ := h ι _ _ (isColimitSumCofan Y) ((toHomotopy A).map Φ)
  let r : (Mod.sum fun _ : s => M) ⟶ M := Mod.sumDesc fun i : s => q i
  let w := Cofan.IsColimit.desc hc'
    fun i => (toHomotopy A).map (Mod.sumι (fun _ : s => M) i)
  obtain ⟨g₀, hg₀⟩ := (toHomotopy A).map_surjective (g ≫ w)
  refine ⟨g₀ ≫ r, ?_, ?_⟩
  · rw [← (toHomotopy A).map_id, ← hΦq, Functor.map_comp, Functor.map_comp, hg₀, ← hg]
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (g ≫ ·) (Cofan.IsColimit.hom_ext hc' _ _ fun i => ?_)
    simp only [w]
    rw [← Category.assoc, Cofan.IsColimit.fac]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    erw [Cofan.IsColimit.fac]
    exact ((toHomotopy A).map_comp _ r).symm.trans
      ((congrArg (toHomotopy A).map ((Mod.sumι_desc _ i).trans (Mod.sumι_desc q _).symm)).trans
        ((toHomotopy A).map_comp _ (Mod.sumDesc q)))
  · have := PComplex.finiteDimensional_range_stringProj b hb s.finite_toSet
    refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (PComplex.stringProj b ↑s)) ?_
    have key : ∀ y, r.toLinearMap y ∈ LinearMap.range (PComplex.stringProj b ↑s) := by
      intro y
      induction y using DirectSum.induction_on with
      | zero => rw [map_zero]; exact zero_mem _
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | of i m =>
        rw [← DirectSum.lof_eq_of A.carrier,
          show r.toLinearMap (lof A.carrier _ (fun _ : s => M.carrier) i m) = (q i).toLinearMap m
            from DirectSum.toModule_lof A.carrier (φ := fun i : s => (q i).toLinearMap) i m]
        refine ⟨PComplex.stringProj b {(i : ι)} m, ?_⟩
        have := LinearMap.congr_fun (PComplex.stringProj_comp b ↑s {(i : ι)}) m
        rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 i.2)] at this
        exact this
    rintro _ ⟨m, rfl⟩
    exact key _

include hA in
/-- A compact object of the homotopy category of `p`-complexes retracts by a homotopy
equivalence onto a finite-dimensional one, its core. -/
theorem exists_finite_retract (hp : 0 < p) (M : Mod A)
    (h : IsCompact.{u} ((toHomotopy A).obj M)) :
    ∃ (N : Mod A) (r : M ⟶ N) (s : N ⟶ M), FiniteDimensional k N.carrier ∧ s ≫ r = 𝟙 N ∧
      (toHomotopy A).map (r ≫ s) = 𝟙 _ := by
  classical
  let dM := M.isInternal.chooseDecomposition
  obtain ⟨f, hf, hfin⟩ := exists_finrank_homotopic hA M h
  rw [← (toHomotopy A).map_id, functor_map_eq_iff] at hf
  obtain ⟨a, -, ha⟩ := hf
  have hsum : LinearMap.id = Mod.Hom.base f + ∑ i ∈ Finset.range p,
      (M.d ^ (p - 1 - i)).comp ((-a.restrictScalars k).comp (M.d ^ i)) := by
    refine LinearMap.ext fun m => ?_
    have h' : f.toLinearMap m - m =
        ∑ i ∈ Finset.range p, (M.d ^ (p - 1 - i)) (a ((M.d ^ i) m)) := by
      refine (ha m).trans ((Finset.sum_range_reflect _ p).symm.trans
        (Finset.sum_congr rfl fun i hi => ?_))
      have := Finset.mem_range.1 hi
      rw [show p - 1 - (p - 1 - i) = i by omega]
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.neg_apply, map_neg, Finset.sum_neg_distrib, Mod.Hom.base_apply,
      LinearMap.coe_restrictScalars, LinearMap.id_apply]
    rw [← h']
    abel
  obtain ⟨P, hP, hPP, hPd, hPfin, h', hh', hPh⟩ :=
    PComplex.exists_core M.grading M.map_mem hp M.pow_eq_zero (Mod.Hom.base f) hsum
  let π : M ⟶ M := ⟨toLinear hA P, hP, LinearMap.congr_fun hPd⟩
  have hπ : π ≫ π = π := Mod.hom_ext fun m => LinearMap.congr_fun hPP m
  refine ⟨Mod.ker (𝟙 M - π), Mod.imageProj π hπ, Mod.kerι (𝟙 M - π), ?_, Mod.ι_imageProj π hπ,
    ?_⟩
  · have hx : ∀ x : (Mod.ker (𝟙 M - π)).carrier,
        (Mod.kerι (𝟙 M - π)).toLinearMap x ∈ LinearMap.range P := fun x =>
      ⟨(Mod.kerι (𝟙 M - π)).toLinearMap x, (sub_eq_zero.1 x.2).symm⟩
    exact FiniteDimensional.of_injective
      ((Mod.Hom.base (Mod.kerι (𝟙 M - π))).codRestrict (LinearMap.range P) hx)
      fun x y hxy => Subtype.ext (congrArg Subtype.val hxy :)
  · rw [Mod.imageProj_ι, ← (toHomotopy A).map_id, functor_map_eq_iff]
    refine ⟨toLinear hA (-h'), fun n m hm => ?_, fun m => ?_⟩
    · have := neg_mem (hh' n m hm)
      rwa [Nat.cast_sub hp, Nat.cast_one] at this
    · rw [← Finset.sum_range_reflect]
      have := congrArg Neg.neg (LinearMap.congr_fun hPh m)
      simp only [LinearMap.sub_apply, LinearMap.id_apply, neg_sub, LinearMap.sum_apply,
        LinearMap.comp_apply] at this
      refine this.trans ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      rw [show p - 1 - (p - 1 - i) = i by omega]
      simp

include hA in
/-- An object of the derived category is compact exactly when it is the image of a
finite-dimensional `p`-complex. -/
theorem isCompact_iff [Fact p.Prime] [CharP k p] (X : DerivedCategory A) :
    IsCompact.{u} X ↔
      ∃ N : Mod A, FiniteDimensional k N.carrier ∧ Nonempty (X ≅ toDerived N) := by
  have := isEquivalence_derivedQ hA
  have := hasCoproducts_derivedCategory (A := A)
  let E := (derivedQ A).asEquivalence
  constructor
  · intro h
    obtain ⟨N, r, s, hN, hsr, hrs⟩ :=
      exists_finite_retract hA (Fact.out : p.Prime).pos (E.inverse.obj X).as (h.map E.symm)
    exact ⟨N, hN, ⟨(E.counitIso.app X).symm ≪≫ (derivedQ A).mapIso
      ⟨(toHomotopy A).map r, (toHomotopy A).map s, ((toHomotopy A).map_comp r s).symm.trans hrs,
        ((toHomotopy A).map_comp s r).symm.trans
          ((congrArg (toHomotopy A).map hsr).trans ((toHomotopy A).map_id N))⟩⟩⟩
  · rintro ⟨N, hN, ⟨e⟩⟩
    have : Module.Finite A.carrier N.carrier :=
      Module.Finite.of_restrictScalars_finite k A.carrier N.carrier
    exact ((isCompact_toHomotopy N).map E).of_iso e.symm

end Ground

end PDG
