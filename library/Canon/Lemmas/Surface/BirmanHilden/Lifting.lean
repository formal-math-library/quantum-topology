/-
Lifting homeomorphisms and isotopies of the marked sphere to the branched double covering.
-/
import Canon.Lemmas.BranchedCover.Homeomorph
import Canon.Lemmas.BranchedCover.TubeLift
import Canon.Lemmas.Surface.BirmanHilden.Cover

/-!
# Lifting to the branched double covering of the marked sphere

All meridians are odd and they generate, so there is one double covering of the sphere branched
at the marked points.  Hence homeomorphisms and isotopies of the sphere that preserve the marked
points lift, and a lift is determined up to the deck transformation.

## Main results

* `Surface.BirmanHilden.exists_homeomorph_over`: uniqueness of the covering.
* `Surface.BirmanHilden.exists_lift_family`: lifts of isotopies of the marked sphere.
* `Surface.BirmanHilden.exists_lift`: lifts of homeomorphisms of the marked sphere.
* `Surface.BirmanHilden.eq_of_comp_eq`: a lift is determined by one value.
-/

open OnePoint Set Topology unitInterval
open BranchedCover InvolutionProduct

noncomputable section

namespace Surface.BirmanHilden

variable {n : ℕ} {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-- The product of the marked points with the line. -/
abbrev lineBranch (n : ℕ) : Set (OnePoint ℂ × ℝ) := branchSet n ×ˢ univ

/-- The complement of the marked lines is path connected. -/
theorem pathConnectedSpace_lineBranch_compl (n : ℕ) : PathConnectedSpace ↥(lineBranch n)ᶜ := by
  have := pathConnectedSpace_compl n
  have h : (lineBranch n)ᶜ = (branchSet n)ᶜ ×ˢ (univ : Set ℝ) := by ext; simp
  rw [h]
  exact isPathConnected_iff_pathConnectedSpace.1
    ((isPathConnected_iff_pathConnectedSpace.2 this).prod
      (convex_univ.isPathConnected univ_nonempty))

/-- All homomorphisms to the group with two elements that are non-trivial on every meridian at a
finite marked point agree. -/
theorem monoidHom_eq_of_meridian (hn : 1 ≤ n)
    {χ χ' : FundamentalGroup ↥(lineBranch n)ᶜ
      ⟨((basePoint n : OnePoint ℂ), 0), fun h => (basePoint n).2 h.1⟩ →* Multiplicative (ZMod 2)}
    (h : ∀ (c : FlatChart (OnePoint ℂ × ℝ) (lineBranch n)) (γ : Path c.base _),
      χ (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c.meridian))) =
        χ' (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c.meridian)))) :
    χ = χ' := by
  have hmemB : ∀ y : OnePoint ℂ × ℝ, y ∈ (lineBranch n)ᶜ ↔ y.1 ∈ (branchSet n)ᶜ := fun y => by
    simp [lineBranch]
  have := pathConnectedSpace_lineBranch_compl n
  obtain ⟨φ, hφ, -, -⟩ := exists_freeBasis hn
  obtain ⟨-, hprj⟩ := bijective_map_levelZero hmemB (basePoint n)
  let pr := (MulEquiv.ofBijective (FundamentalGroup.map (lineProj hmemB)
    (levelZero hmemB (basePoint n))) hprj).trans φ
  refine (MonoidHom.cancel_right pr.symm.surjective).1 (FreeGroup.ext_hom
    (χ.comp pr.symm.toMonoidHom) (χ'.comp pr.symm.toMonoidHom) fun k => ?_)
  obtain ⟨c, -, -, hc⟩ := exists_flatChart_slot k
  let γ : Path c.base (levelZero hmemB (basePoint n)) := PathConnectedSpace.somePath _ _
  have hconj : IsConj (pr (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c.meridian)))) (FreeGroup.of k) := by
    have hm := FundamentalGroup.map_fundamentalGroupMulEquivOfPath (lineProj hmemB) γ
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c.meridian))
    refine (congrArg (fun z => IsConj (φ z) (FreeGroup.of k)) hm).mpr ?_
    exact hφ k _ _ fun t => congrArg Prod.fst (hc t)
  obtain ⟨u, hu⟩ := isConj_iff.1 hconj
  rw [← hu]
  have key : ∀ (f : FreeGroup (Fin n) →* Multiplicative (ZMod 2)) (x y : FreeGroup (Fin n)),
      f (x * y * x⁻¹) = f y := fun f x y => by
    rw [map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]
  rw [key, key]
  exact (congrArg χ (pr.symm_apply_apply _)).trans ((h c γ).trans
    (congrArg χ' (pr.symm_apply_apply _)).symm)

/-- The part over the unmarked points is path connected. -/
theorem pathConnectedSpace_over {p : M → OnePoint ℂ × ℝ}
    (hp : Manifold3.IsDoubleBranchedCover p (lineBranch n)) :
    PathConnectedSpace ↥(p ⁻¹' (lineBranch n)ᶜ) :=
  have := pathConnectedSpace_lineBranch_compl n
  pathConnectedSpace_preimage_compl hp ⟨(∞, 0), mem_insert _ _, mem_univ _⟩

/-- A lift of the identity is determined by one value over an unmarked point. -/
theorem eq_of_comp_eq {p : M → OnePoint ℂ × ℝ} {p' : M' → OnePoint ℂ × ℝ}
    (hp : Manifold3.IsDoubleBranchedCover p (lineBranch n))
    (hp' : Manifold3.IsDoubleBranchedCover p' (lineBranch n)) {f g : M → M'} (hf : Continuous f)
    (hg : Continuous g) (hfg : ∀ y, p' (f y) = p y) (hgg : ∀ y, p' (g y) = p y)
    {a : M} (ha : p a ∉ lineBranch n) (h : f a = g a) : f = g := by
  have := pathConnectedSpace_over hp
  have hkey := (isCoveringMap_restrictPreimage hp').eq_of_comp_eq
    (g₁ := fun y : ↥(p ⁻¹' (lineBranch n)ᶜ) =>
      (⟨f y, by rw [mem_preimage, hfg]; exact y.2⟩ : ↥(p' ⁻¹' (lineBranch n)ᶜ)))
    (g₂ := fun y : ↥(p ⁻¹' (lineBranch n)ᶜ) =>
      (⟨g y, by rw [mem_preimage, hgg]; exact y.2⟩ : ↥(p' ⁻¹' (lineBranch n)ᶜ)))
    ((hf.comp continuous_subtype_val).subtype_mk fun y => by
      rw [mem_preimage, Function.comp_apply, hfg]; exact y.2)
    ((hg.comp continuous_subtype_val).subtype_mk fun y => by
      rw [mem_preimage, Function.comp_apply, hgg]; exact y.2)
    (funext fun y => Subtype.ext ((hfg y).trans (hgg y).symm)) ⟨a, ha⟩ (Subtype.ext h)
  funext y
  by_cases hy : p y ∈ lineBranch n
  · exact (existsUnique_of_mem hp' hy).unique (hfg y) (hgg y)
  · exact congrArg Subtype.val (congrFun hkey ⟨y, hy⟩)

/-- The character of a branched covering at a point over an unmarked point. -/
theorem exists_character {p : M → OnePoint ℂ × ℝ}
    (hp : Manifold3.IsDoubleBranchedCover p (lineBranch n)) (hB : (lineBranch n).Nonempty)
    {x : ↥(lineBranch n)ᶜ} (b : (lineBranch n)ᶜ.restrictPreimage p ⁻¹' {x}) :
    ∃ χ : FundamentalGroup ↥(lineBranch n)ᶜ x →* Multiplicative (ZMod 2),
      (FundamentalGroup.mapOfEq ⟨_, (isCoveringMap_restrictPreimage hp).continuous⟩ b.2).range =
        χ.ker ∧
      ∀ (c : FlatChart (OnePoint ℂ × ℝ) (lineBranch n)) (γ : Path c.base x),
        χ (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c.meridian))) =
            Multiplicative.ofAdd 1 := by
  have := pathConnectedSpace_lineBranch_compl n
  obtain ⟨b, hb⟩ := b
  obtain rfl : (lineBranch n)ᶜ.restrictPreimage p b = x := hb
  obtain ⟨χ, -, hχ, hμ⟩ := exists_monoidHom_range_map_eq_ker hp hB b
  exact ⟨χ, Eq.trans (congrArg MonoidHom.range
    (MonoidHom.ext fun g => FundamentalGroup.mapOfEq_rfl_apply _ g)) hχ, hμ⟩

/-- **Uniqueness of the covering**, through given points over one unmarked point. -/
theorem exists_homeomorph_over [LocallyPathConnectedSpace M] [LocallyPathConnectedSpace M']
    (hn : 1 ≤ n) {p : M → OnePoint ℂ × ℝ} {p' : M' → OnePoint ℂ × ℝ}
    (hp : Manifold3.IsDoubleBranchedCover p (lineBranch n))
    (hp' : Manifold3.IsDoubleBranchedCover p' (lineBranch n))
    {a : M} {a' : M'} (ha : p a = ((basePoint n : OnePoint ℂ), 0))
    (ha' : p' a' = ((basePoint n : OnePoint ℂ), 0)) :
    ∃ φ : M ≃ₜ M', (∀ y, p' (φ y) = p y) ∧ φ a = a' := by
  set x : ↥(lineBranch n)ᶜ := ⟨((basePoint n : OnePoint ℂ), 0), fun h => (basePoint n).2 h.1⟩
  have hB : (lineBranch n).Nonempty := ⟨(∞, 0), mem_insert _ _, mem_univ _⟩
  have := pathConnectedSpace_lineBranch_compl n
  have := pathConnectedSpace_over hp
  have := pathConnectedSpace_over hp'
  have := (isOpen_preimage_compl hp).locallyPathConnectedSpace
  have := (isOpen_preimage_compl hp').locallyPathConnectedSpace
  let e : (lineBranch n)ᶜ.restrictPreimage p ⁻¹' {x} :=
    ⟨⟨a, by rw [mem_preimage, ha]; exact x.2⟩, Subtype.ext ha⟩
  let e' : (lineBranch n)ᶜ.restrictPreimage p' ⁻¹' {x} :=
    ⟨⟨a', by rw [mem_preimage, ha']; exact x.2⟩, Subtype.ext ha'⟩
  obtain ⟨χ, hr, hχ⟩ := exists_character hp hB e
  obtain ⟨χ', hr', hχ'⟩ := exists_character hp' hB e'
  have hχχ : χ = χ' := monoidHom_eq_of_meridian hn fun c γ => (hχ c γ).trans (hχ' c γ).symm
  subst hχχ
  obtain ⟨ψ, hψ, hψe⟩ := (isCoveringMap_restrictPreimage hp).exists_homeomorph_of_range_eq
    (isCoveringMap_restrictPreimage hp') e e' (hr.trans hr'.symm)
  have hψ' : ∀ b, p' (ψ b) = p b := fun b => congrArg Subtype.val (hψ b)
  have hψs : ∀ b, p (ψ.symm b) = p' b := fun b => by
    have h1 := hψ' (ψ.symm b)
    rw [ψ.apply_symm_apply] at h1
    exact h1.symm
  obtain ⟨F, hF, hFp, hFψ⟩ := exists_continuous_extension hp hp' ψ.continuous hψ'
  obtain ⟨G, hG, hGp, hGψ⟩ := exists_continuous_extension hp' hp ψ.symm.continuous hψs
  have ha₀ : p a ∉ lineBranch n := by rw [ha]; exact x.2
  have ha₀' : p' a' ∉ lineBranch n := by rw [ha']; exact x.2
  have hFa : F a = a' :=
    (hFψ e.1).trans ((congrArg Subtype.val hψe).trans rfl)
  have hGa : G a' = a := (hGψ e'.1).trans (congrArg Subtype.val (by rw [← hψe]; simp : _ = e.1))
  have hGF := eq_of_comp_eq hp hp (hG.comp hF) continuous_id
    (fun y => (hGp _).trans (hFp y)) (fun _ => rfl) ha₀ (by simp [hFa, hGa])
  have hFG := eq_of_comp_eq hp' hp' (hF.comp hG) continuous_id
    (fun y => (hFp _).trans (hGp y)) (fun _ => rfl) ha₀' (by simp [hFa, hGa])
  exact ⟨⟨⟨F, G, congrFun hGF, congrFun hFG⟩, hF, hG⟩, hFp, hFa⟩

/-! ### Slices -/

variable {S : Type*} [TopologicalSpace S] {q : S → OnePoint ℂ}

/-- The covering map is continuous. -/
theorem IsBranchedOver.continuous_fun (hq : IsBranchedOver n q) : Continuous q :=
  continuous_fst.comp ((continuous_of_isDoubleBranchedCover hq).comp
    (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))))

/-- A homeomorphism of the product with the line that keeps the heights has homeomorphisms as
slices. -/
theorem exists_slices (φ : S × ℝ ≃ₜ S × ℝ) (h : ∀ y, (φ y).2 = y.2) :
    ∃ f : ℝ → S ≃ₜ S, Continuous (fun y : ℝ × S => f y.1 y.2) ∧
      Continuous (fun y : ℝ × S => (f y.1).symm y.2) ∧ ∀ t x, φ (x, t) = (f t x, t) := by
  have hs : ∀ y, (φ.symm y).2 = y.2 := fun y => by
    conv_rhs => rw [← φ.apply_symm_apply y]
    rw [h]
  have hv : ∀ t x, φ (x, t) = ((φ (x, t)).1, t) := fun t x => Prod.ext rfl (h (x, t))
  have hv' : ∀ t x, φ.symm (x, t) = ((φ.symm (x, t)).1, t) := fun t x => Prod.ext rfl (hs (x, t))
  refine ⟨fun t =>
    { toFun := fun x => (φ (x, t)).1
      invFun := fun x => (φ.symm (x, t)).1
      left_inv := fun x => by
        show (φ.symm ((φ (x, t)).1, t)).1 = x
        rw [← hv, φ.symm_apply_apply]
      right_inv := fun x => by
        show (φ ((φ.symm (x, t)).1, t)).1 = x
        rw [← hv', φ.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, ?_, ?_, hv⟩
  · exact (φ.continuous.comp continuous_swap).fst
  · exact (φ.symm.continuous.comp continuous_swap).fst

/-- **Lifts of families.**  A jointly continuous family of homeomorphisms of the sphere that
preserve the marked points lifts, through a given point over the image of the base point. -/
theorem exists_lift_family [LocallyPathConnectedSpace S] (hn : 1 ≤ n) (hq : IsBranchedOver n q)
    {G : ℝ → OnePoint ℂ ≃ₜ OnePoint ℂ} (hG : Continuous fun y : ℝ × OnePoint ℂ => G y.1 y.2)
    (hG' : Continuous fun y : ℝ × OnePoint ℂ => (G y.1).symm y.2)
    (hP : ∀ t, G t '' branchSet n = branchSet n) {a a' : S} (ha : q a = basePoint n)
    (ha' : q a' = G 0 (q a)) :
    ∃ f : ℝ → S ≃ₜ S, Continuous (fun y : ℝ × S => f y.1 y.2) ∧
      Continuous (fun y : ℝ × S => (f y.1).symm y.2) ∧ (∀ t x, q (f t x) = G t (q x)) ∧
        f 0 a = a' := by
  let Φ : OnePoint ℂ × ℝ ≃ₜ OnePoint ℂ × ℝ :=
    { toFun := fun y => (G y.2 y.1, y.2)
      invFun := fun y => ((G y.2).symm y.1, y.2)
      left_inv := fun y => by simp
      right_inv := fun y => by simp
      continuous_toFun := (hG.comp continuous_swap).prodMk continuous_snd
      continuous_invFun := (hG'.comp continuous_swap).prodMk continuous_snd }
  have hΦ : Φ '' lineBranch n = lineBranch n := by
    ext ⟨z, t⟩
    constructor
    · rintro ⟨⟨z', t'⟩, ⟨hz, -⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨hP t' ▸ mem_image_of_mem _ hz, mem_univ _⟩
    · rintro ⟨hz, -⟩
      obtain ⟨z', hz', rfl⟩ := (hP t).symm ▸ hz
      exact ⟨(z', t), ⟨hz', mem_univ _⟩, rfl⟩
  have hp' : Manifold3.IsDoubleBranchedCover (Φ.symm ∘ Prod.map q (id : ℝ → ℝ)) (lineBranch n) := by
    have := isDoubleBranchedCover_homeomorph_comp hq Φ.symm
    rwa [show Φ.symm '' lineBranch n = lineBranch n by
      conv_lhs => rw [← hΦ, ← image_comp, Φ.symm_comp_self, image_id]] at this
  obtain ⟨φ, hφ, hφa⟩ := exists_homeomorph_over (M := S × ℝ) (M' := S × ℝ) hn
    (p := Prod.map q id) hq hp' (a := (a, 0)) (a' := (a', 0)) (by simp [ha])
    (by
      show Φ.symm (q a', 0) = _
      rw [Homeomorph.symm_apply_eq, ha', ha]
      rfl)
  have hval : ∀ y, (q (φ y).1, (φ y).2) = Φ (q y.1, y.2) := fun y => by
    have := congrArg Φ (hφ y)
    rwa [Function.comp_apply, Φ.apply_symm_apply] at this
  obtain ⟨f, hf, hf', hfφ⟩ := exists_slices φ fun y =>
    show (φ y).2 = y.2 from congrArg (fun z : OnePoint ℂ × ℝ => z.2) (hval y)
  refine ⟨f, hf, hf', fun t x => ?_, ?_⟩
  · have := congrArg Prod.fst (hval (x, t))
    rwa [hfφ] at this
  · exact congrArg Prod.fst ((hfφ 0 a).symm.trans hφa)

/-- **Lifts of homeomorphisms.** -/
theorem exists_lift [LocallyPathConnectedSpace S] (hn : 1 ≤ n) (hq : IsBranchedOver n q)
    {g : OnePoint ℂ ≃ₜ OnePoint ℂ} (hg : g '' branchSet n = branchSet n) {a a' : S}
    (ha : q a = basePoint n) (ha' : q a' = g (q a)) :
    ∃ f : S ≃ₜ S, (∀ x, q (f x) = g (q x)) ∧ f a = a' := by
  obtain ⟨f, -, -, hf, hfa⟩ := exists_lift_family hn hq (G := fun _ => g)
    (g.continuous.comp continuous_snd) (g.symm.continuous.comp continuous_snd) (fun _ => hg) ha ha'
  exact ⟨f 0, hf 0, hfa⟩

/-- Two continuous maps over one map of the sphere that agree at a point over an unmarked point
are equal. -/
theorem eq_of_lift_eq (hq : IsBranchedOver n q) {f g : S → S} (hf : Continuous f)
    (hg : Continuous g) (hfq : ∀ x, q (f x) = q x) (hgq : ∀ x, q (g x) = q x) {a : S}
    (ha : q a ∉ branchSet n) (h : f a = g a) : f = g := by
  have := eq_of_comp_eq (p := Prod.map q (id : ℝ → ℝ)) (p' := Prod.map q id) hq hq
    (f := fun y : S × ℝ => (f y.1, y.2)) (g := fun y : S × ℝ => (g y.1, y.2))
    ((hf.comp continuous_fst).prodMk continuous_snd)
    ((hg.comp continuous_fst).prodMk continuous_snd) (fun y => Prod.ext (hfq y.1) rfl)
    (fun y => Prod.ext (hgq y.1) rfl) (a := (a, 0)) (fun hm => ha hm.1) (by rw [h])
  funext x
  exact congrArg Prod.fst (congrFun this (x, 0))

/-- The two points over the base point. -/
theorem exists_fiber (hq : IsBranchedOver n q) :
    ∃ a b : S, a ≠ b ∧ q a = basePoint n ∧ q b = basePoint n ∧
      ∀ x, q x = basePoint n → x = a ∨ x = b := by
  have h := (hq.1 ((basePoint n : OnePoint ℂ), 0) fun h => (basePoint n).2 h.1).natCard_fiber
  rw [Nat.card_fin] at h
  obtain ⟨u, v, huv, hu⟩ := Set.ncard_eq_two.1 ((Nat.card_coe_set_eq _).symm.trans h)
  have hu' : Prod.map q (id : ℝ → ℝ) u = ((basePoint n : OnePoint ℂ), 0) := by
    have : u ∈ Prod.map q (id : ℝ → ℝ) ⁻¹' {((basePoint n : OnePoint ℂ), (0 : ℝ))} := by
      rw [hu]; exact mem_insert _ _
    exact this
  have hv' : Prod.map q (id : ℝ → ℝ) v = ((basePoint n : OnePoint ℂ), 0) := by
    have : v ∈ Prod.map q (id : ℝ → ℝ) ⁻¹' {((basePoint n : OnePoint ℂ), (0 : ℝ))} := by
      rw [hu]; exact mem_insert_of_mem _ rfl
    exact this
  have e : ∀ w : S × ℝ, Prod.map q (id : ℝ → ℝ) w = ((basePoint n : OnePoint ℂ), 0) →
      w = (w.1, 0) := fun w hw => Prod.ext rfl (congrArg (fun z : OnePoint ℂ × ℝ => z.2) hw)
  refine ⟨u.1, v.1, fun h1 => huv ?_, congrArg Prod.fst hu', congrArg Prod.fst hv', fun x hx => ?_⟩
  · rw [e u hu', e v hv', h1]
  · have : ((x, 0) : S × ℝ) ∈ Prod.map q (id : ℝ → ℝ) ⁻¹' {((basePoint n : OnePoint ℂ), 0)} :=
      Prod.ext hx rfl
    rw [hu] at this
    rcases this with h1 | h1
    · exact Or.inl (congrArg Prod.fst h1)
    · exact Or.inr (congrArg Prod.fst (mem_singleton_iff.1 h1))

end Surface.BirmanHilden
