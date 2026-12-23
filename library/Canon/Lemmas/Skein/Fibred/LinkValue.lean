/-
The value of a framed link in a fibred three-manifold.
-/
import Canon.Lemmas.Skein.Fibred.Invariance
import Canon.Lemmas.Skein.Fibred.ShadowDiagram
import Canon.Lemmas.Skein.Fibred.HalfTwistFraming
import Canon.Lemmas.Skein.Fibred.JoinBands
import Canon.Lemmas.Skein.BandFamilyMap

/-!
# The value of a framed link

Let `p : M → F` be a smoothly fibred map from an oriented three-manifold to a surface.  A regular
band germ has a value in the module of link diagrams of `F`: the class of a shadow diagram of its
cores, times the power of `-A³` given by its half-twist number.  This file extends the value to
all framed links of `M`.

A band germ is put in general position by the end of a smooth family of diffeomorphisms of `M`;
by the invariance of the value along smooth families of band germs, the value of the germ so
obtained does not depend on the family.  A framed link is swept out by a family of bands, and two
families of bands sweeping out the same link are joined through band germs; so the link has a
value, which is the same for isotopic links and is carried along by smooth families of
diffeomorphisms of `M`.

## Main definitions

* `Skein.Fibred.IsRegValue`: the value of a band germ after it has been put in general position.
* `Skein.Fibred.IsLinkValue`: the value of a framed link.

## Main results

* `Skein.Fibred.IsRegValue.unique`, `Skein.Fibred.exists_isRegValue`: the value after general
  position exists and is unique.
* `Skein.Fibred.IsGermFamily.isRegValue_eq`, `Skein.Fibred.SameFraming.isRegValue_eq`: it is
  constant along smooth families of band germs and depends only on the cores and the tangent
  planes along them.
* `Skein.Fibred.exists_isLinkValue`, `Skein.Fibred.IsLinkValue.unique`: every framed link has
  exactly one value.
* `Skein.Fibred.IsLinkValue.eq_of_isotopic`: isotopic framed links have the same value.
* `Skein.Fibred.Reaches.isLinkValue`: the value of a regular band germ reached from a framed
  link is the value of the link.
* `Skein.Fibred.IsLinkValue.of_diffeomorph_family`: the value is carried along by smooth
  families of diffeomorphisms of `M`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

variable {R : Type*} [CommRing R] {A : Rˣ} {T : Set F → Prop}

variable (R A T) in
/-- The element `x` is the value of the band germ `g` after it has been put in general position:
some smooth family of diffeomorphisms of `M`, starting at the identity, ends at a
diffeomorphism which carries `g` to a regular band germ with value `x`. -/
def IsRegValue (o : Manifold.Orientation I M) (p : M → F) {n : ℕ} (g : Fin n → ℝ × ℝ → M)
    (x : LoopSkein T R A (∅ : Set F)) : Prop :=
  ∃ Ψ : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Ψ q.1 q.2) ∧
    (∀ x, Ψ 0 x = x) ∧ IsRegularGerm o p (fun i q => Ψ 1 (g i q)) ∧
    IsValue R A T o p (fun i q => Ψ 1 (g i q)) x

/-- Every band germ has a value after being put in general position. -/
theorem exists_isRegValue [T2Space M] [T2Space F] {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsSmoothlyFibred o p) {n : ℕ} {g : Fin n → ℝ × ℝ → M} (hg : IsBandGerm I g) :
    ∃ x, IsRegValue R A T o p g x := by
  obtain ⟨Ψ, hΨ, h0, hreg⟩ := exists_diffeomorph_family_isRegularGerm' hp
    (ι := Unit) (n := fun _ => n) (g := fun _ => g) (fun _ => hg)
  obtain ⟨x, hx⟩ := (hreg ()).exists_isValue (R := R) (A := A) (T := T) hp
  exact ⟨x, Ψ, hΨ, h0, hreg (), hx⟩

/-- Along a smooth family of band germs with regular ends, a value of the first end is a value
of the last. -/
theorem IsGermFamily.isValue_right [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C) {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) (h0 : IsRegularGerm o p (G 0))
    (h1 : IsRegularGerm o p (G 1)) {x : LoopSkein T R A (∅ : Set F)}
    (hx : IsValue R A T o p (G 0) x) : IsValue R A T o p (G 1) x := by
  obtain ⟨x₁, hx₁⟩ := h1.exists_isValue (R := R) (A := A) (T := T) hp
  rw [hG.isValue_eq hp hT h0 h1 hx hx₁]
  exact hx₁

/-- The value of a band germ after general position does not depend on the way it was put in
general position. -/
theorem IsRegValue.unique [T2Space M] [T2Space F] {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsSmoothlyFibred o p) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C) {n : ℕ}
    {g : Fin n → ℝ × ℝ → M} (hg : IsBandGerm I g) {x x' : LoopSkein T R A (∅ : Set F)}
    (hx : IsRegValue R A T o p g x) (hx' : IsRegValue R A T o p g x') : x = x' := by
  obtain ⟨Ψ, hΨ, hΨ0, hreg, hval⟩ := hx
  obtain ⟨Ψ', hΨ', hΨ'0, hreg', hval'⟩ := hx'
  obtain ⟨Θ, hΘ, hΘ0, hΘreg⟩ := exists_diffeomorph_family_isRegularGerm' hp
    (ι := Fin 3) (n := fun _ => n)
    (g := ![g, fun i q => Ψ 1 (g i q), fun i q => Ψ' 1 (g i q)])
    (by
      intro j
      fin_cases j
      · exact hg
      · exact hg.comp_diffeomorph (Ψ 1)
      · exact hg.comp_diffeomorph (Ψ' 1))
  have hr0 : IsRegularGerm o p fun i q => Θ 1 (g i q) := hΘreg 0
  have hr1 : IsRegularGerm o p fun i q => Θ 1 (Ψ 1 (g i q)) := hΘreg 1
  have hr2 : IsRegularGerm o p fun i q => Θ 1 (Ψ' 1 (g i q)) := hΘreg 2
  -- a common target value
  have key : ∀ (Ξ : ℝ → M ≃ₘ⟮I, I⟯ M),
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Ξ q.1 q.2) → (∀ x, Ξ 0 x = x) →
      IsRegularGerm o p (fun i q => Ξ 1 (g i q)) →
      IsRegularGerm o p (fun i q => Θ 1 (Ξ 1 (g i q))) →
      ∀ y, IsValue R A T o p (fun i q => Ξ 1 (g i q)) y →
        IsValue R A T o p (fun i q => Θ 1 (g i q)) y := by
    intro Ξ hΞ hΞ0 hΞreg hΘΞreg y hy
    -- first move by `Θ`
    have hfam1 : IsGermFamily I fun u i q => Θ u (Ξ 1 (g i q)) :=
      (hg.comp_diffeomorph (Ξ 1)).isGermFamily_diffeomorph hΘ contDiff_id
    have hy1 : IsValue R A T o p (fun i q => Θ 1 (Ξ 1 (g i q))) y := by
      refine hfam1.isValue_right hp hT ?_ hΘΞreg ?_
      · simpa only [hΘ0] using hΞreg
      · simpa only [hΘ0] using hy
    -- then undo `Ξ`
    have hfam2 : IsGermFamily I fun u i q => Θ 1 (Ξ (1 - u) (g i q)) :=
      (hg.isGermFamily_diffeomorph hΞ (contDiff_const.sub contDiff_id)).comp_diffeomorph (Θ 1)
    have := hfam2.isValue_right hp hT (by simpa using hΘΞreg) (by simpa [hΞ0] using hr0)
      (by simpa using hy1)
    simpa [hΞ0] using this
  have h1 := key Ψ hΨ hΨ0 hreg hr1 x hval
  have h2 := key Ψ' hΨ' hΨ'0 hreg' hr2 x' hval'
  exact IsValue.unique hp hr0 h1 h2

/-- A value of a regular band germ is its value after general position. -/
theorem IsValue.isRegValue {o : Manifold.Orientation I M} {p : M → F} {n : ℕ}
    {g : Fin n → ℝ × ℝ → M} (hg : IsRegularGerm o p g) {x : LoopSkein T R A (∅ : Set F)}
    (hx : IsValue R A T o p g x) : IsRegValue R A T o p g x :=
  ⟨fun _ => Diffeomorph.refl I M ∞, contMDiff_snd, fun _ => rfl, hg, hx⟩

/-- The value after general position is constant along a smooth family of band germs. -/
theorem IsGermFamily.isRegValue_eq [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C) {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) {x₀ x₁ : LoopSkein T R A (∅ : Set F)}
    (hx₀ : IsRegValue R A T o p (G 0) x₀) (hx₁ : IsRegValue R A T o p (G 1) x₁) : x₀ = x₁ := by
  have hg0 : IsBandGerm I (G 0) := hG.2 0 (Set.left_mem_Icc.2 zero_le_one)
  have hg1 : IsBandGerm I (G 1) := hG.2 1 (Set.right_mem_Icc.2 zero_le_one)
  obtain ⟨Θ, hΘ, hΘ0, hΘreg⟩ := exists_diffeomorph_family_isRegularGerm' hp
    (ι := Fin 2) (n := fun _ => n) (g := ![G 0, G 1])
    (by
      intro j
      fin_cases j
      · exact hg0
      · exact hg1)
  have hr0 : IsRegularGerm o p fun i q => Θ 1 (G 0 i q) := hΘreg 0
  have hr1 : IsRegularGerm o p fun i q => Θ 1 (G 1 i q) := hΘreg 1
  obtain ⟨y, hy⟩ := hr0.exists_isValue (R := R) (A := A) (T := T) hp
  have hy' : IsValue R A T o p (fun i q => Θ 1 (G 1 i q)) y :=
    (hG.comp_diffeomorph (Θ 1)).isValue_right hp hT hr0 hr1 hy
  rw [IsRegValue.unique hp hT hg0 hx₀ ⟨Θ, hΘ, hΘ0, hr0, hy⟩,
    IsRegValue.unique hp hT hg1 hx₁ ⟨Θ, hΘ, hΘ0, hr1, hy'⟩]

/-- Band germs which frame the same curves with the same tangent planes have the same value
after general position. -/
theorem SameFraming.isRegValue_eq [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C) {n n' : ℕ}
    {g : Fin n → ℝ × ℝ → M} {g' : Fin n' → ℝ × ℝ → M} (h : SameFraming I g g')
    (hg : IsBandGerm I g) (hg' : IsBandGerm I g') {x x' : LoopSkein T R A (∅ : Set F)}
    (hx : IsRegValue R A T o p g x) (hx' : IsRegValue R A T o p g' x') : x = x' := by
  obtain ⟨Θ, hΘ, hΘ0, hΘreg⟩ := exists_diffeomorph_family_isRegularGerm' hp
    (ι := Bool) (n := fun j => cond j n n')
    (g := fun j => match j with
      | true => g
      | false => g')
    (by
      intro j
      cases j
      · exact hg'
      · exact hg)
  have hr0 : IsRegularGerm o p fun i q => Θ 1 (g i q) := hΘreg true
  have hr1 : IsRegularGerm o p fun i q => Θ 1 (g' i q) := hΘreg false
  obtain ⟨y, hy⟩ := hr0.exists_isValue (R := R) (A := A) (T := T) hp
  obtain ⟨y', hy'⟩ := hr1.exists_isValue (R := R) (A := A) (T := T) hp
  rw [IsRegValue.unique hp hT hg hx ⟨Θ, hΘ, hΘ0, hr0, hy⟩,
    IsRegValue.unique hp hT hg' hx' ⟨Θ, hΘ, hΘ0, hr1, hy'⟩]
  exact (h.comp_diffeomorph hg hg' (Θ 1)).isValue_eq hp hr0 hr1 hy hy'

/-- Every framed link has a value: an element which is the value after general position of
every family of bands that sweeps it out. -/
theorem exists_forall_isRegValue [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    (L : FramedLink I M) :
    ∃ x : LoopSkein T R A (∅ : Set F), ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b →
      (L : Set M) = bandSet b → IsRegValue R A T o p b x := by
  obtain ⟨n₀, b₀, hb₀, hL₀⟩ := L.exists_bands
  obtain ⟨x, hx⟩ := exists_isRegValue (R := R) (A := A) (T := T) hp hb₀.isBandGerm
  refine ⟨x, fun n b hb hL => ?_⟩
  obtain ⟨G, hG, hG0, hG1⟩ := exists_isGermFamily_sameFraming hb₀ hb (hL₀.symm.trans hL)
  have hg1 : IsBandGerm I (G 1) := hG.2 1 (Set.right_mem_Icc.2 zero_le_one)
  obtain ⟨x₁, hx₁⟩ := exists_isRegValue (R := R) (A := A) (T := T) hp hg1
  obtain ⟨x', hx'⟩ := exists_isRegValue (R := R) (A := A) (T := T) hp hb.isBandGerm
  have e1 : x = x₁ := hG.isRegValue_eq hp hT (by rw [hG0]; exact hx) hx₁
  have e2 : x₁ = x' := hG1.isRegValue_eq hp hT hg1 hb.isBandGerm hx₁ hx'
  rw [e1, e2]
  exact hx'

variable (R A T) in
/-- The element `x` is the **value of the framed link** `L`: it is the value after general
position of every family of bands that sweeps out `L`. -/
def IsLinkValue (o : Manifold.Orientation I M) (p : M → F) (L : FramedLink I M)
    (x : LoopSkein T R A (∅ : Set F)) : Prop :=
  ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b → (L : Set M) = bandSet b →
    IsRegValue R A T o p b x

/-- Every framed link has a value. -/
theorem exists_isLinkValue [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    (L : FramedLink I M) : ∃ x, IsLinkValue R A T o p L x :=
  exists_forall_isRegValue hp hT L

/-- The value of a framed link is unique. -/
theorem IsLinkValue.unique [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {L : FramedLink I M} {x x' : LoopSkein T R A (∅ : Set F)}
    (hx : IsLinkValue R A T o p L x) (hx' : IsLinkValue R A T o p L x') : x = x' := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  exact IsRegValue.unique hp hT hb.isBandGerm (hx n b hb hL) (hx' n b hb hL)

/-- The value after general position of one family of bands sweeping out a framed link is the
value of the link. -/
theorem IsRegValue.isLinkValue [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {L : FramedLink I M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hL : (L : Set M) = bandSet b) {x : LoopSkein T R A (∅ : Set F)}
    (hx : IsRegValue R A T o p b x) : IsLinkValue R A T o p L x := by
  obtain ⟨y, hy⟩ := exists_isLinkValue (R := R) (A := A) hp hT L
  rw [IsRegValue.unique hp hT hb.isBandGerm hx (hy n b hb hL)]
  exact hy

/-- The value of a framed link is the value of every framed link joined to it by an isotopy of
bands. -/
theorem IsLinkValue.of_bandIsotopic [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {L L' : FramedLink I M} (h : L.BandIsotopic L') {x : LoopSkein T R A (∅ : Set F)}
    (hx : IsLinkValue R A T o p L x) : IsLinkValue R A T o p L' x := by
  obtain ⟨n, G, hsm, hband, h0, h1⟩ := h
  have hG : IsGermFamily I G := ⟨hsm, fun u hu => (hband u hu).isBandGerm⟩
  have hb1 := hband 1 (Set.right_mem_Icc.2 zero_le_one)
  obtain ⟨y, hy⟩ := exists_isRegValue (R := R) (A := A) (T := T) hp hb1.isBandGerm
  rw [hG.isRegValue_eq hp hT (hx n (G 0) (hband 0 (Set.left_mem_Icc.2 zero_le_one)) h0) hy]
  exact hy.isLinkValue hp hT hb1 h1

/-- Isotopic framed links have the same value. -/
theorem IsLinkValue.eq_of_isotopic [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {L L' : FramedLink I M} (h : L.IsotopicB L') {x x' : LoopSkein T R A (∅ : Set F)}
    (hx : IsLinkValue R A T o p L x) (hx' : IsLinkValue R A T o p L' x') : x = x' := by
  classical
  choose f hf using fun L : FramedLink I M =>
    exists_isLinkValue (R := R) (A := A) (T := T) hp hT L
  have key : f L = f L' := by
    refine FramedLink.IsotopicB.map_eq (f := f) ?_ h
    intro L₁ L₂ h₁₂
    exact IsLinkValue.unique hp hT ((hf L₁).of_bandIsotopic hp hT h₁₂) (hf L₂)
  rw [IsLinkValue.unique hp hT hx (hf L), IsLinkValue.unique hp hT hx' (hf L'), key]

/-- If a framed link reaches a regular band germ, the value of the germ is the value of the
link. -/
theorem Reaches.isLinkValue [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {L : FramedLink I M} {n : ℕ} {g : Fin n → ℝ × ℝ → M} (h : Reaches I L g)
    (hg : IsRegularGerm o p g) {x : LoopSkein T R A (∅ : Set F)}
    (hx : IsValue R A T o p g x) : IsLinkValue R A T o p L x := by
  obtain ⟨G, hG, hG0, hL, rfl⟩ := h
  obtain ⟨y, hy⟩ := exists_isRegValue (R := R) (A := A) (T := T) hp hG0.isBandGerm
  rw [← hG.isRegValue_eq hp hT hy (hx.isRegValue hg)]
  exact hy.isLinkValue hp hT hG0 hL

/-- A smooth family of diffeomorphisms of `M` starting at the identity carries a framed link to
a framed link with the same value. -/
theorem IsLinkValue.of_diffeomorph_family [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsSmoothlyFibred o p)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C) {Ξ : ℝ → M ≃ₘ⟮I, I⟯ M}
    (hΞ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × M => Ξ q.1 q.2) (hΞ0 : ∀ x, Ξ 0 x = x)
    {L L' : FramedLink I M} (hL' : (L' : Set M) = Ξ 1 '' (L : Set M))
    {x : LoopSkein T R A (∅ : Set F)} (hx : IsLinkValue R A T o p L x) :
    IsLinkValue R A T o p L' x := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hL₀ : (L : Set M) = bandSet b := hL
  have hfam : IsGermFamily I fun u i q => Ξ u (b i q) :=
    hb.isBandGerm.isGermFamily_diffeomorph hΞ contDiff_id
  have hΞ1 : MDifferentiable I I (Ξ 1) := (Ξ 1).contMDiff.mdifferentiable (by simp)
  have hΞ1' : MDifferentiable I I (Ξ 1).symm := (Ξ 1).symm.contMDiff.mdifferentiable (by simp)
  have hb1 : IsBandFamily I fun i q => Ξ 1 (b i q) :=
    hb.comp_of_injOn (Ξ 1).contMDiff (Ξ 1).injective.injOn
      (fun x _ => injective_mfderiv_of_leftInverse (hΞ1 x) (hΞ1' _) (Ξ 1).symm_apply_apply)
      (fun x hx => isInteriorPoint_of_rightInverse hΞ1 hΞ1' (Ξ 1).symm_apply_apply
        (Ξ 1).apply_symm_apply (by
          obtain ⟨i, s, t, ht, rfl⟩ := hx
          exact hb.2.2.2.2 i s t ht))
  obtain ⟨y, hy⟩ := exists_isRegValue (R := R) (A := A) (T := T) hp hb1.isBandGerm
  have h0 : IsRegValue R A T o p (fun i q => Ξ 0 (b i q)) x := by
    simpa only [hΞ0] using hx n b hb hL₀
  rw [hfam.isRegValue_eq hp hT h0 hy]
  refine hy.isLinkValue hp hT hb1 ?_
  rw [hL', hL₀, bandSet_comp]

end Skein.Fibred
