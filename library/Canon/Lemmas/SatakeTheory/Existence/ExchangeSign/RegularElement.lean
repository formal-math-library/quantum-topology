import Canon.Lemmas.DerivedGeometry.ClosedSupport.CellAcyclic
import Canon.Lemmas.DerivedGeometry.FlatDescent.DegreeZeroFlat
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyDetection
import Canon.Lemmas.DerivedGeometry.Postnikov.Comparison

/-!
# Multiplication by a regular element on the homology of modules

Let `δ` be a regular element of an algebra `A`, and `M` a semifree module over the resolution of
`A`.  The resolution with a cell that bounds `δ` is quasi-isomorphic to the resolution of `A / δ`,
so the base change of `M` to `A / δ` is the cone of `δ` on `M`.  If it has no homology in degree
`n + 1`, then `δ` is injective on the homology of `M` in degree `n`.

## Main results

* `SatakeTheory.mem_boundaries_of_isOddCell`: modules over an algebra with an odd cell;
* `SatakeTheory.exists_isHomologyBijective_oneCell`: the resolution of the quotient;
* `SatakeTheory.mem_boundaries_of_quotient`: multiplication by `δ`.
-/

universe u v

open CategoryTheory DerivedGeometry CommDGAlgCat

namespace SatakeTheory

open SemifreeModule IsOddCell

/-- A cycle of degree `n` whose multiple by `f` bounds is a boundary if the base change along an
odd cell over `f` has no homology in degree `n + 1`. -/
theorem mem_boundaries_of_isOddCell {k : Type v} [CommRing k] {R A : DGAlgCat.{u} k} {φ : R ⟶ A}
    {f : R.carrier} {e : A.carrier} (h : IsOddCell φ f e) {M : SemifreeModule R} {n : ℤ}
    (ha : (M.baseChange φ).toDGModule.HomologyVanishes (n + 1)) {y : M.toDGModule.carrier}
    (hy : y ∈ M.toDGModule.cycles n) (hf : f • y ∈ M.toDGModule.boundaries n) :
    y ∈ M.toDGModule.boundaries n := by
  have key : ∀ y u : M.basis →₀ R.carrier, y ∈ M.degSubgroup n →
      extendD R M.differential y = 0 → u ∈ M.degSubgroup (n + 1) →
      extendD R M.differential u = f • y →
      ∃ v ∈ M.degSubgroup (n + 1), extendD R M.differential v = y := by
    intro y u hy hdy hu hdu
    have hd0 : extendD A (fun i => (M.differential i).mapRange φ.toAlgHom (map_zero _))
        (combine (φ := φ) (e := e) (-u) y) = 0 := by
      rw [h.extendD_baseChange_combine, map_neg, hdu, neg_add_cancel, hdy, neg_zero]
      exact h.finsupp_ext (by rw [fstMap_combine, map_zero]) (by rw [sndMap_combine, map_zero])
    obtain ⟨w', hw', hdw'⟩ := DGModule.mem_boundaries.1 (ha
      (show combine (φ := φ) (e := e) (-u) y ∈ (M.baseChange φ).toDGModule.cycles (n + 1) from
        ⟨fun i => h.combine_mem M.degree (fun i => neg_mem (hu i))
          (fun i => by rw [add_sub_cancel_right]; exact hy i) i, hd0⟩))
    let w₀ : M.basis →₀ A.carrier := w'
    have e₁ : -extendD R M.differential (h.sndMap w₀) = y :=
      ((h.sndMap_extendD M.differential w₀).symm.trans (congrArg h.sndMap hdw')).trans
        (h.sndMap_combine _ _)
    refine ⟨-h.sndMap w₀, neg_mem fun i => ?_, (map_neg _ _).trans e₁⟩
    have := h.snd_mem (show w₀ i ∈ A.deg (n + 1 + 1 - M.degree i) from hw' i)
    rw [show n + 1 - M.degree i = n + 1 + 1 - M.degree i - 1 by ring]
    exact this
  obtain ⟨u, hu, hdu⟩ := DGModule.mem_boundaries.1 hf
  exact DGModule.mem_boundaries.2 (key y u hy.1 hy.2 hu hdu)

section Resolution

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A A₀ : CommAlgCat.{u} k} (π : A ⟶ A₀) {δ : A}
  {R R₀ : CommDGAlgCat.{u} k} {p : R ⟶ (degreeZeroAlgebras k).obj A}
  {p₀ : R₀ ⟶ (degreeZeroAlgebras k).obj A₀} {r : R ⟶ R₀}

/-- **The resolution of an algebra with a cell that bounds a regular element resolves the
quotient.** -/
theorem exists_isHomologyBijective_oneCell (hδ : δ ∈ nonZeroDivisors A)
    (hπ : Function.Surjective π.hom) (hker : RingHom.ker π.hom = Ideal.span {δ})
    (hp : Function.Surjective p.hom.toAlgHom)
    (hpk : ∀ a, p.hom.toAlgHom a = 0 → R.obj.d a = 0 → ∃ c, p.hom.toAlgHom c = 0 ∧ R.obj.d c = a)
    (hp₀ : Function.Surjective p₀.hom.toAlgHom)
    (hpk₀ : ∀ a, p₀.hom.toAlgHom a = 0 → R₀.obj.d a = 0 →
      ∃ c, p₀.hom.toAlgHom c = 0 ∧ R₀.obj.d c = a)
    (hr : r ≫ p₀ = p ≫ (degreeZeroAlgebras k).map π)
    {f : R.obj.carrier} (hf : f ∈ R.obj.deg 0) (hdf : R.obj.d f = 0) (hfδ : p.hom.toAlgHom f = δ) :
    ∃ F : (oneCell hf hdf).total ⟶ R₀, (oneCell hf hdf).incl ≫ F = r ∧ IsHomologyBijective F := by
  replace hr : ∀ a, p₀.hom.toAlgHom (r.hom.toAlgHom a) = π.hom (p.hom.toAlgHom a) := fun a =>
    DFunLike.congr_fun (congrArg (fun g => g.hom.toAlgHom) hr) a
  have hπδ : π.hom δ = 0 :=
    RingHom.mem_ker.1 (hker ▸ Ideal.mem_span_singleton_self δ)
  obtain ⟨c, -, hc⟩ := hpk₀ (r.hom.toAlgHom f) ((hr f).trans ((congrArg π.hom hfδ).trans hπδ))
    ((r.hom.map_d f).symm.trans ((congrArg r.hom.toAlgHom hdf).trans (map_zero _)))
  let e := (DirectSum.decompose R₀.obj.deg c 1).1
  have he : e ∈ R₀.obj.deg 1 := SetLike.coe_mem _
  have hde : R₀.obj.d e = r.hom.toAlgHom f :=
    (CommDGAlgCat.d_decompose (A := R₀) c 1).trans
      ((congrArg (fun x => (DirectSum.decompose R₀.obj.deg x (1 - 1)).1) hc).trans
        (DirectSum.decompose_of_mem_same _ (r.hom.map_mem hf)))
  have he₀ : p₀.hom.toAlgHom e = 0 := eq_zero_of_mem_degreeZeroDeg one_ne_zero (p₀.hom.map_mem he)
  let F : (oneCell hf hdf).total ⟶ R₀ :=
    CellExtension.liftCycles _ _ _ _ r (y := fun _ => e) (fun _ => by simpa using he) fun _ => hde
  have hF₁ : (oneCell hf hdf).incl ≫ F = r := CellExtension.incl_liftCycles _ _ _ _ r _ _
  have hF₂ : F.hom.toAlgHom (oneCellGen hf hdf) = e :=
    CellExtension.liftCycles_gen _ _ _ _ r _ _ PUnit.unit
  let h := oneCell_isOddCell hf hdf
  have hF : ∀ a b, p₀.hom.toAlgHom (F.hom.toAlgHom ((oneCell hf hdf).incl.hom.toAlgHom a +
      oneCellGen hf hdf * (oneCell hf hdf).incl.hom.toAlgHom b)) = π.hom (p.hom.toAlgHom a) :=
    fun a b => by
      rw [map_add, map_add, map_mul, map_mul, hF₂, he₀, zero_mul, add_zero, ← hr]
      exact congrArg (fun g => p₀.hom.toAlgHom (g.hom.toAlgHom a)) hF₁
  refine ⟨F, hF₁, (isHomologyBijective_of_surjective _ hp₀ hpk₀).of_trans
    (isHomologyBijective_of_surjective _ (fun a₀ => ?_) fun x hx hdx => ?_)⟩
  · obtain ⟨a, ha⟩ := hπ a₀
    obtain ⟨b, hb⟩ := hp a
    exact ⟨_, (hF b 0).trans ((congrArg π.hom hb).trans ha)⟩
  · obtain ⟨a, ha⟩ : ∃ a, h.fst x = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, h.snd x = b := ⟨_, rfl⟩
    have h₁ := h.fst_d x
    have h₂ := h.snd_d x
    have hx' := h.map_fst_add_gen_mul_snd x
    rw [hdx, map_zero, ha, hb] at h₁
    rw [hdx, map_zero, hb, zero_eq_neg] at h₂
    rw [ha, hb] at hx'
    have hd : ∀ a, p.hom.toAlgHom (R.obj.d a) = 0 := fun a => p.hom.map_d a
    have hpb : p.hom.toAlgHom b = 0 := by
      refine (mem_nonZeroDivisors_iff.1 hδ).1 _ ?_
      have h₃ := congrArg p.hom.toAlgHom h₁
      rw [map_zero, map_add, hd, zero_add, map_mul, hfδ] at h₃
      exact h₃.symm
    obtain ⟨b', -, hb'⟩ := hpk b hpb h₂
    obtain ⟨s, hs⟩ : ∃ s, p.hom.toAlgHom a = p.hom.toAlgHom f * s := by
      rw [hfδ]
      exact Ideal.mem_span_singleton.1
        (hker ▸ RingHom.mem_ker.2 ((hF a b).symm.trans ((congrArg _ hx').trans hx)))
    obtain ⟨t, u, ht, htu⟩ := (isHomologyBijective_of_surjective _ hp hpk).1
      (s + p.hom.toAlgHom b') rfl
    replace htu : p.hom.toAlgHom t = s + p.hom.toAlgHom b' := (add_zero _).symm.trans htu
    have hfd : ∀ c, R.obj.d (f * c) = f * R.obj.d c := fun c => by
      rw [R.obj.d_mul c hf, hdf, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul]
    obtain ⟨c, hc, hdc⟩ := hpk (a + f * b' - f * t)
      (by rw [map_sub, map_add, map_mul, map_mul, htu, hs, mul_add, sub_self])
      (by rw [map_sub, map_add, hfd, hfd, hb', ht, mul_zero, sub_zero, ← h₁])
    refine ⟨(oneCell hf hdf).incl.hom.toAlgHom c +
      oneCellGen hf hdf * (oneCell hf hdf).incl.hom.toAlgHom (t - b'), ?_, ?_⟩
    · exact (hF c _).trans ((congrArg π.hom hc).trans (map_zero _))
    · rw [h.d_eq, hdc, map_sub, ht, hb', zero_sub, neg_neg, ← hx', mul_sub, sub_add_sub_cancel,
        add_sub_cancel_right]

/-- **A regular element is injective on the homology of a module in degree `n`** if the base change
to the quotient has no homology in degree `n + 1`. -/
theorem mem_boundaries_of_quotient (hδ : δ ∈ nonZeroDivisors A)
    (hπ : Function.Surjective π.hom) (hker : RingHom.ker π.hom = Ideal.span {δ})
    (hp : Function.Surjective p.hom.toAlgHom)
    (hpk : ∀ a, p.hom.toAlgHom a = 0 → R.obj.d a = 0 → ∃ c, p.hom.toAlgHom c = 0 ∧ R.obj.d c = a)
    (hp₀ : Function.Surjective p₀.hom.toAlgHom)
    (hpk₀ : ∀ a, p₀.hom.toAlgHom a = 0 → R₀.obj.d a = 0 →
      ∃ c, p₀.hom.toAlgHom c = 0 ∧ R₀.obj.d c = a)
    (hr : r ≫ p₀ = p ≫ (degreeZeroAlgebras k).map π)
    {f : R.obj.carrier} (hf : f ∈ R.obj.deg 0) (hdf : R.obj.d f = 0) (hfδ : p.hom.toAlgHom f = δ)
    {M : SemifreeModule R.obj} {n : ℤ}
    (hM : (M.baseChange r.hom).toDGModule.HomologyVanishes (n + 1)) {y : M.toDGModule.carrier}
    (hy : y ∈ M.toDGModule.cycles n) (hfy : f • y ∈ M.toDGModule.boundaries n) :
    y ∈ M.toDGModule.boundaries n := by
  obtain ⟨F, rfl, hF⟩ :=
    exists_isHomologyBijective_oneCell π hδ hπ hker hp hpk hp₀ hpk₀ hr hf hdf hfδ
  refine mem_boundaries_of_isOddCell (oneCell_isOddCell hf hdf) ?_ hy hfy
  refine homologyVanishes_of_baseChange (fun _ : Unit => F)
    (fun _ => isFlatMap_of_isHomologyBijective hF) (fun q => ⟨(), ?_⟩) _ fun _ => ?_
  · exact ⟨_, (PrimeSpectrum.comapEquiv (RingEquiv.ofBijective _
      (bijective_zeroHomologyMap_of_isHomologyBijective hF))).symm_apply_apply q⟩
  · exact (SemifreeModule.baseChange_baseChange M (oneCell hf hdf).incl.hom F.hom).symm ▸ hM

end Resolution

end SatakeTheory
