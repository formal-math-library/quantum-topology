import Canon.Lemmas.StableMappingClass.RationalLoop.Models

/-!
# The homology of the rational model in degree one

The integral cocycles of degree one are the quotient of the integral cochains of degree zero, a
contractible simplicial set, by the translations by the constants. So they have the homology of
a circle, and every rational class is the image of an integral one after dividing by an integer.

## Main definitions

* `StableMappingClass.RationalLoop.shiftSES`: the sequence of the translation by one.
* `StableMappingClass.RationalLoop.latticeMap`: the scaled inclusion of the integral cocycles.

## Main results

* `StableMappingClass.RationalLoop.homol_degreeOne_eq_zero`, `exists_span_homol_degreeOne`: the
  homology of the model.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace StableMappingClass.RationalLoop

variable {L X : SSet.{0}}

/-- A constant map is zero on homology in positive degrees. -/
theorem mapH_const_eq_zero (v : X _⦋0⦌) (i : ℕ) :
    mapH (SSet.const v : L ⟶ X) (i + 1) = 0 := by
  have e : freeS.map (SSet.const v : L ⟶ X) = augment L ≫ vertexLine v := by
    refine NatTrans.ext (funext fun n => freeS_ext fun x => ?_)
    refine (map_simplexElt _ n x).trans ?_
    show _ = (show ℚ from ((augment L).app n).hom (simplexElt x)) • simplexElt _
    rw [augment_simplexElt, one_smul]
    rfl
  have h : ∀ x : homol (𝟙_ SMod) (i + 1), x = 0 := fun x => homol_const_succ_eq_zero _ i x
  refine LinearMap.ext fun x => ?_
  rw [mapH, e, homolMap_comp, LinearMap.comp_apply, LinearMap.zero_apply]
  exact (congrArg _ (h _)).trans (map_zero _)

/-- A space contractible onto a vertex has no homology in positive degrees. -/
theorem homol_eq_zero_of_homotopic_const {v : X _⦋0⦌} (h : Homotopic (SSet.const v) (𝟙 X))
    (i : ℕ) (x : homol (freeS.obj X) (i + 1)) : x = 0 := by
  rw [← LinearMap.id_apply (R := ℚ) x, ← mapH_id, ← h.mapH_eq, mapH_const_eq_zero,
    LinearMap.zero_apply]

/-- A space contractible onto a vertex has one component. -/
theorem zeroClass_eq_of_homotopic_const {v : X _⦋0⦌} (h : Homotopic (SSet.const v) (𝟙 X))
    (u : X _⦋0⦌) : zeroClass (simplexElt u) = zeroClass (simplexElt v) := by
  have e := LinearMap.congr_fun (h.mapH_eq 0) (zeroClass (simplexElt u))
  rw [mapH, mapH, homolMap_zeroClass, homolMap_zeroClass, map_simplexElt, map_simplexElt] at e
  refine e.symm.trans (congrArg zeroClass (congrArg simplexElt ?_))
  show X.map _ v = v
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from SimplexCategory.isTerminalZero.hom_ext _ _,
    op_id, Functor.map_id_apply]

/-- The cochains are contractible onto zero. -/
theorem homotopic_const_cochainSpace (A : Type) [AddCommGroup A] (n : ℕ) :
    Homotopic (SSet.const (0 : (cochainSpace A n).obj (op ⦋0⦌))) (𝟙 (cochainSpace A n)) :=
  Homotopic.of_map (cochainContraction A n)
    (by ext k c; exact ι₀_cochainContraction A n k c)
    (ι₁_cochainContraction A n)

/-- The translation of integral cochains by one. -/
def shiftMap : cochainSpace ℤ 0 ⟶ cochainSpace ℤ 0 where
  app k := ↾fun c s => c s + 1

/-- The translation is injective. -/
theorem shiftMap_injective (k : SimplexCategoryᵒᵖ) : Function.Injective (shiftMap.app k) :=
  fun _ _ h => funext fun s => add_right_cancel (congrFun h s)

/-- Integral cochains with equal coboundaries differ by a constant. -/
theorem exists_eq_add_const {m : ℕ} {c c' : (cochainSpace ℤ 0) _⦋m⦌}
    (h : (coboundaryMap ℤ 0).app _ c = (coboundaryMap ℤ 0).app _ c') :
    ∃ j : ℤ, c = fun s => c' s + j := by
  let s₀ : (Δ[m] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have h0 : SSet.coboundary (fun s => c s - c' s) = 0 := by
    have := (map_sub (SSet.coboundaryHom (A := ℤ) (Δ[m] : SSet.{0}) 0) c c')
    refine this.trans ?_
    exact sub_eq_zero.2 (congrArg Subtype.val h)
  refine ⟨c s₀ - c' s₀, funext fun s => ?_⟩
  have e : c s - c' s = c s₀ - c' s₀ := SSet.cocycle_zero_apply_eq _ h0 s s₀
  show c s = c' s + (c s₀ - c' s₀)
  rw [← e, add_sub_cancel]

/-- The translation less the identity, on free vector spaces. -/
def shiftDiff : freeS.obj (cochainSpace ℤ 0) ⟶ freeS.obj (cochainSpace ℤ 0) :=
  freeS.map shiftMap - 𝟙 _

/-- The translation less the identity is injective. -/
theorem shiftDiff_injective (m : ℕ) : Function.Injective (shiftDiff.app (op ⦋m⦌)) := by
  refine (injective_iff_map_eq_zero (shiftDiff.app (op ⦋m⦌)).hom).2 fun z hz => ?_
  let f : (cochainSpace ℤ 0) _⦋m⦌ → (cochainSpace ℤ 0) _⦋m⦌ := fun c => shiftMap.app _ c
  let w : (cochainSpace ℤ 0) _⦋m⦌ →₀ ℚ := z
  have hw : Finsupp.mapDomain f w = w := sub_eq_zero.1 hz
  have hstep : ∀ c, w (f c) = w c := fun c => by
    conv_lhs => rw [← hw]
    exact Finsupp.mapDomain_apply (shiftMap_injective _) w c
  have horbit : ∀ (n : ℕ) c, w (fun s => c s + (n : ℤ)) = w c := by
    intro n
    induction n with
    | zero => intro c; exact congrArg w (funext fun s => add_zero _)
    | succ n ih =>
      intro c
      rw [← hstep c, ← ih (f c)]
      refine congrArg w (funext fun s => ?_)
      show c s + ((n + 1 : ℕ) : ℤ) = c s + 1 + (n : ℤ)
      push_cast
      ring
  refine Finsupp.ext fun c => ?_
  by_contra hc
  let s₀ : (Δ[m] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  refine Set.infinite_range_of_injective (f := fun n : ℕ => fun s => c s + (n : ℤ))
    (fun a b hab => ?_) (w.support.finite_toSet.subset ?_)
  · exact_mod_cast add_left_cancel (congrFun hab s₀)
  · rintro _ ⟨n, rfl⟩
    exact Finsupp.mem_support_iff.2 ((horbit n c).trans_ne hc)

/-- The translations and the coboundary give a short exact sequence. -/
def shiftSES : SES where
  sub := freeS.obj (cochainSpace ℤ 0)
  mid := freeS.obj (cochainSpace ℤ 0)
  quo := freeS.obj (SSet.cocycleSpace ℤ 1)
  incl := shiftDiff
  proj := freeS.map (coboundaryMap ℤ 0)
  incl_injective := shiftDiff_injective
  proj_surjective m := Finsupp.mapDomain_surjective (coboundaryMap_surjective m)
  comp_eq_zero := by
    rw [shiftDiff, Preadditive.sub_comp, sub_eq_zero, Category.id_comp, ← Functor.map_comp]
    congr 1
    ext k c
    refine Subtype.ext ((map_add (SSet.coboundaryHom (A := ℤ) _ 0) c fun _ => 1).trans ?_)
    have hconst : SSet.coboundaryHom (A := ℤ) (SSet.stdSimplex.obj k.unop) 0 (fun _ => 1) = 0 :=
      funext fun y => by simp [SSet.coboundaryHom, SSet.coboundary, Fin.sum_univ_two]
    exact (congrArg (SSet.coboundaryHom (A := ℤ) _ 0 c + ·) hconst).trans (add_zero _)
  exists_of_proj_eq_zero m z hz := by
    let Q := LinearMap.range (shiftDiff.app (op ⦋m⦌)).hom
    let g := fun c : (cochainSpace ℤ 0) _⦋m⦌ => simplexElt (X := cochainSpace ℤ 0) c
    choose s hs using fun v => coboundaryMap_surjective (A := ℤ) (n := 0) m v
    let sec : (freeS.obj (SSet.cocycleSpace ℤ 1)).obj (op ⦋m⦌) ⟶
        (freeS.obj (cochainSpace ℤ 0)).obj (op ⦋m⦌) :=
      ModuleCat.freeDesc (↾fun v => g (s v))
    have hQ : ∀ c, g c - g (s ((coboundaryMap ℤ 0).app _ c)) ∈ Q := by
      intro c
      obtain ⟨j, hj⟩ := exists_eq_add_const (hs ((coboundaryMap ℤ 0).app _ c)).symm
      let c' := s ((coboundaryMap ℤ 0).app _ c)
      have hstep : ∀ i : ℤ, g (fun t => c' t + (i + 1)) - g (fun t => c' t + i) ∈ Q := fun i => by
        refine ⟨g (fun t => c' t + i), ?_⟩
        refine (congrArg (· - g _) (map_simplexElt shiftMap _ _)).trans ?_
        exact congrArg (fun v => g v - g _) (funext fun t => add_assoc _ _ _)
      have hall : ∀ i : ℤ, g (fun t => c' t + i) - g c' ∈ Q := by
        intro i
        induction i using Int.induction_on with
        | zero => simp
        | succ i ih => simpa using add_mem (hstep i) ih
        | pred i ih =>
          have := sub_mem ih (hstep (-(i : ℤ) - 1))
          simpa [sub_add_cancel] using this
      have e : g c = g (fun t => c' t + j) := congrArg g hj
      have hmem := hall j
      rwa [← e] at hmem
    have key : Q.mkQ ∘ₗ (sec.hom ∘ₗ ((freeS.map (coboundaryMap ℤ 0)).app (op ⦋m⦌)).hom) = Q.mkQ :=
      congrArg ModuleCat.Hom.hom (freeS_ext (f := ModuleCat.ofHom _) (g := ModuleCat.ofHom _)
        fun c => by
          refine (congrArg (fun t => Q.mkQ (sec.hom t)) (map_simplexElt _ _ c)).trans ?_
          refine (congrArg Q.mkQ (ModuleCat.freeDesc_apply _ _)).trans ?_
          exact ((Submodule.Quotient.eq Q).2 (hQ c)).symm)
    have h := LinearMap.congr_fun key z
    rw [LinearMap.comp_apply, LinearMap.comp_apply, show
      ((freeS.map (coboundaryMap ℤ 0)).app (op ⦋m⦌)).hom z = 0 from hz, map_zero, map_zero] at h
    exact (Submodule.Quotient.mk_eq_zero Q).1 h.symm

/-- The integral cocycles of degree one have no homology above degree one. -/
theorem homol_cocycleInt_eq_zero (i : ℕ) (x : homol shiftSES.quo (i + 2)) : x = 0 := by
  have h : shiftSES.δ (i + 1) x = 0 :=
    homol_eq_zero_of_homotopic_const (homotopic_const_cochainSpace ℤ 0) i _
  obtain ⟨b, rfl⟩ := shiftSES.exists_proj_eq x h
  rw [show b = 0 from homol_eq_zero_of_homotopic_const (homotopic_const_cochainSpace ℤ 0) (i + 1) b,
    map_zero]

/-- The integral cocycles of degree one have at most a line in degree one. -/
theorem exists_span_homol_cocycleInt : ∃ u : homol (freeS.obj (SSet.cocycleSpace ℤ 1)) 1,
    ∀ x : homol (freeS.obj (SSet.cocycleSpace ℤ 1)) 1, ∃ r : ℚ, x = r • u := by
  have hinj : Function.Injective (shiftSES.δ 0) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨b, rfl⟩ := shiftSES.exists_proj_eq x hx
    rw [show b = 0 from
      homol_eq_zero_of_homotopic_const (homotopic_const_cochainSpace ℤ 0) 0 b, map_zero]
  by_cases h : ∀ x : homol (freeS.obj (SSet.cocycleSpace ℤ 1)) 1, x = 0
  · exact ⟨0, fun x => ⟨0, by rw [h x, smul_zero]⟩⟩
  obtain ⟨u, hu⟩ := not_forall.1 h
  let e := zeroClass (simplexElt (0 : (cochainSpace ℤ 0).obj (op ⦋0⦌)))
  have hline : ∀ y : homol shiftSES.sub 0, ∃ r : ℚ, y = r • e := fun y => by
    obtain ⟨z, rfl⟩ := zeroClass_surjective y
    exact ⟨_, zeroClass_eq_smul
      (zeroClass_eq_of_homotopic_const (homotopic_const_cochainSpace ℤ 0)) z⟩
  refine ⟨u, fun x => ?_⟩
  obtain ⟨a, ha⟩ := hline (shiftSES.δ 0 u)
  obtain ⟨b, hb⟩ := hline (shiftSES.δ 0 x)
  have ha0 : a ≠ 0 := fun h0 =>
    hu (hinj ((ha.trans (by rw [h0]; exact zero_smul _ _)).trans (map_zero _).symm))
  refine ⟨b / a, hinj (hb.trans ((map_smul _ _ _).trans ((congrArg ((b / a) • ·) ha).trans
    ((smul_smul _ _ _).trans (congrArg (· • e) (div_mul_cancel₀ b ha0))))).symm)⟩

/-- The integral cocycles inside the rational ones, scaled. -/
def latticeMap (r : ℚ) : SSet.cocycleSpace ℤ 1 ⟶ underlying (cocycleMod 1) where
  app k := ↾fun c => ⟨fun s => r * (c.1 s : ℚ), by
    refine funext fun y => ?_
    have h := congrArg ((AddMonoidHom.mulLeft r).comp (Int.castAddHom ℚ)) (congrFun c.2 y)
    simpa [SSet.coboundaryHom, SSet.coboundary, coboundaryLinear, map_sum, map_zsmul,
      mul_left_comm] using! h⟩

/-- The scaled inclusion is injective. -/
theorem latticeMap_mono {r : ℚ} (hr : r ≠ 0) : Mono (latticeMap r) :=
  have (k : SimplexCategoryᵒᵖ) : Mono ((latticeMap r).app k) :=
    (mono_iff_injective _).2 fun _ _ h => Subtype.ext (funext fun s => Int.cast_injective
      (mul_left_cancel₀ hr (congrFun (congrArg Subtype.val h) s)))
  NatTrans.mono_of_mono_app _

/-- Every rational chain is integral after dividing the lattice by a multiple of some integer. -/
theorem exists_mem_range_latticeMap {n : ℕ}
    (z : (freeS.obj (underlying (cocycleMod 1))).obj (op ⦋n⦌)) :
    ∃ m : ℕ, 0 < m ∧ ∀ m' : ℕ, 0 < m' → m ∣ m' →
      z ∈ Set.range ((freeS.map (latticeMap (m' : ℚ)⁻¹)).app (op ⦋n⦌)).hom := by
  have H : ∀ v : (underlying (cocycleMod 1)) _⦋n⦌ →₀ ℚ, ∃ m : ℕ, 0 < m ∧ ∀ m' : ℕ, 0 < m' →
      m ∣ m' → (show (freeS.obj (underlying (cocycleMod 1))).obj (op ⦋n⦌) from v) ∈
        Set.range ((freeS.map (latticeMap (m' : ℚ)⁻¹)).app (op ⦋n⦌)).hom := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => exact ⟨1, Nat.one_pos, fun m' _ _ => ⟨0, map_zero _⟩⟩
    | add a b ha hb =>
      obtain ⟨k, hk, hk'⟩ := ha
      obtain ⟨l, hl, hl'⟩ := hb
      refine ⟨k * l, Nat.mul_pos hk hl, fun m' hm' hd => ?_⟩
      obtain ⟨a', ea⟩ := hk' m' hm' ((dvd_mul_right k l).trans hd)
      obtain ⟨b', eb⟩ := hl' m' hm' ((dvd_mul_left l k).trans hd)
      exact ⟨a' + b', (map_add _ a' b').trans (congrArg₂ (· + ·) ea eb)⟩
    | single x q =>
      let f : (Δ[n] : SSet.{0}) _⦋1⦌ → ℚ := x.1
      have := Fintype.ofFinite ((Δ[n] : SSet.{0}) _⦋1⦌)
      refine ⟨∏ s, (f s).den, Finset.prod_pos fun s _ => (f s).den_pos, fun m' hm' hd => ?_⟩
      let g : (Δ[n] : SSet.{0}) _⦋1⦌ → ℤ := fun s => (f s).num * (m' / (f s).den : ℕ)
      have hg : ∀ s, (g s : ℚ) = (m' : ℚ) * f s := fun s => by
        obtain ⟨j, rfl⟩ := (Finset.dvd_prod_of_mem _ (Finset.mem_univ s)).trans hd
        simp only [g, Nat.mul_div_cancel_left j (f s).den_pos]
        push_cast
        rw [mul_right_comm, mul_comm ((f s).den : ℚ), Rat.mul_den_eq_num]
      have hgc : SSet.coboundary g = 0 := funext fun y => Int.cast_injective (α := ℚ) (by
        have h := congrArg ((m' : ℚ) * ·) (congrFun x.2 y)
        simpa [SSet.coboundaryHom, SSet.coboundary, coboundaryLinear, Finset.mul_sum, hg,
          mul_left_comm] using! h)
      refine ⟨Finsupp.single ⟨g, hgc⟩ q, Finsupp.mapDomain_single.trans ?_⟩
      refine congrArg (fun t => Finsupp.single t q) (Subtype.ext (funext fun s => ?_))
      show (m' : ℚ)⁻¹ * (g s : ℚ) = f s
      rw [hg, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hm'.ne')]
  exact H z

/-- The rational model of degree one has no homology above degree one. -/
theorem homol_degreeOne_eq_zero (i : ℕ)
    (c : homol (freeS.obj (underlying (cocycleMod 1))) (i + 2)) : c = 0 := by
  obtain ⟨z, hz⟩ := exists_chain (i + 2) c
  obtain ⟨m, hm, hm'⟩ := exists_mem_range_latticeMap z
  have := latticeMap_mono (r := (m : ℚ)⁻¹) (inv_ne_zero (Nat.cast_ne_zero.2 hm.ne'))
  obtain ⟨c', rfl⟩ := hz _ (freeS_map_injective (latticeMap (m : ℚ)⁻¹)) (hm' m hm dvd_rfl)
  rw [show c' = 0 from homol_cocycleInt_eq_zero i c', map_zero]

/-- The rational model of degree one has at most a line in degree one. -/
theorem exists_span_homol_degreeOne : ∃ u : homol (freeS.obj (underlying (cocycleMod 1))) 1,
    ∀ c, ∃ r : ℚ, c = r • u := by
  by_cases h : ∀ c : homol (freeS.obj (underlying (cocycleMod 1))) 1, c = 0
  · exact ⟨0, fun c => ⟨0, by rw [h c, smul_zero]⟩⟩
  obtain ⟨u, hu⟩ := not_forall.1 h
  refine ⟨u, fun c => ?_⟩
  obtain ⟨z, hz⟩ := exists_chain 1 c
  obtain ⟨z', hz'⟩ := exists_chain 1 u
  obtain ⟨k, hk, hk'⟩ := exists_mem_range_latticeMap z
  obtain ⟨l, hl, hl'⟩ := exists_mem_range_latticeMap z'
  have hkl : 0 < k * l := Nat.mul_pos hk hl
  have := latticeMap_mono (r := ((k * l : ℕ) : ℚ)⁻¹) (inv_ne_zero (Nat.cast_ne_zero.2 hkl.ne'))
  have hinj := freeS_map_injective (latticeMap ((k * l : ℕ) : ℚ)⁻¹)
  obtain ⟨c', hc'⟩ := hz _ hinj (hk' _ hkl (dvd_mul_right k l))
  obtain ⟨u', hu'⟩ := hz' _ hinj (hl' _ hkl (dvd_mul_left l k))
  obtain ⟨w, hw⟩ := exists_span_homol_cocycleInt
  obtain ⟨a, rfl⟩ := hw c'
  obtain ⟨b, rfl⟩ := hw u'
  have hb : b ≠ 0 := fun h0 => hu (by rw [← hu', h0, zero_smul, map_zero])
  exact ⟨a / b, by rw [← hc', ← hu', map_smul, map_smul, smul_smul, div_mul_cancel₀ a hb]⟩

end StableMappingClass.RationalLoop
