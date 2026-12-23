import Canon.Other.Proofs.Lemmas.Manifold.Casson.DiagonalPresentation
import Canon.Other.Proofs.Lemmas.Manifold.Casson.GenericPresentation
import Canon.Other.Proofs.Lemmas.Manifold.Casson.PairBlowDown
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Uniqueness

/-!
# Reaching homology spheres from the sphere by switches

A homology sphere is surgery on a link without linking and with framings `±1`. Switches of
crossings of one component with itself keep these properties and lead to a link in which that
component is an unknot on its own; this is then blown down, and in the end the sphere is left. So
a function of homology spheres unchanged by oriented homeomorphisms and by such switches has
everywhere its value on the sphere.

## Main results

* `Canon.eq_sphere_of_selfSwitch`
-/

noncomputable section

open Set Function Canon.Link.IsOpenTubeFamily
open scoped Manifold ContDiff

namespace Canon

open OrientedHomologySphere (sphere)

namespace Link

variable {L : Link} {f : Fin L.numComponents → ℤ}

/-- Surgery on a link without linking and with framings `±1` gives a homology sphere. -/
theorem exists_homologySphere_isIntegralSurgery (hlk : ∀ i j (h : i ≠ j), L.linkingNumber h = 0)
    (hu : ∀ i, IsUnit (f i)) :
    ∃ M : OrientedHomologySphere, L.IsIntegralSurgery f M.orientation := by
  obtain ⟨T, hT, -⟩ := L.exists_orientedTubes f
  obtain ⟨M, ψ, σ, g⟩ := hT.1.exists_isSurgeryGluing
  exact ⟨⟨M, g.isIntegralHomologySphere_of_split hT hu hlk⟩, T, ψ, σ, hT, g⟩

/-- Surgeries on one link with the same integers are positively homeomorphic. -/
theorem IsIntegralSurgery.areOrientedHomeomorphic {M N : OrientedHomologySphere}
    (hM : L.IsIntegralSurgery f M.orientation) (hN : L.IsIntegralSurgery f N.orientation) :
    AreOrientedHomeomorphic M.orientation N.orientation := by
  obtain ⟨v, hv, hvf⟩ := SpatialFramedLink.exists_framingNumber_eq_apply L f
  let G : SpatialFramedLink := ⟨L, v, hv⟩
  have hG : G.framingNumber = f := funext hvf
  obtain ⟨d, hd⟩ := SpatialFramedLink.exists_diffeomorph_of_isIntegralSurgery (K := G) (K' := G)
    (SpatialFramedLink.isIsotopic_refl G) (hG ▸ hM) (hG ▸ hN)
  exact ⟨d.toHomeomorph,
    isTopologicallyOrientationPreserving_of_mdifferentiable (d.mdifferentiable (by simp)) hd⟩

/-- An unknot with framing `±1` presents the sphere. -/
theorem isIntegralSurgery_sphere_of_isUnknot (h₁ : L.numComponents = 1) {i : Fin L.numComponents}
    (hi : (L.sublink {i}).IsUnknot) (hu : IsUnit (f i)) :
    L.IsIntegralSurgery f sphere.orientation := by
  obtain ⟨T, hT, hl⟩ := L.exists_orientedTubes f
  let u : Unique (Fin L.numComponents) :=
    ⟨⟨i⟩, fun a => Fin.ext (by have := a.2; have := i.2; omega)⟩
  have hS := hT.exists_isFramedSurgeryGluing_sphere hl i hi (Int.isUnit_iff.1 hu)
    (Fin L.numComponents)
  rw [show (fun _ : Fin L.numComponents => sphereTube T i) = sphereTube T from
    funext fun a => congrArg (sphereTube T) (Subsingleton.elim _ _)] at hS
  obtain ⟨σ, ψ, g⟩ := hS
  exact ⟨T, _, _, hT, hT.1.isSurgeryGluing_of_isFramedSurgeryGluing g⟩

/-- An unknotted component beside another one is blown down: the same surgeries are presented by
a link with one component fewer, again without linking and with framings `±1`. -/
theorem exists_blowDown_integralSurgery (hlk : ∀ i j (h : i ≠ j), L.linkingNumber h = 0)
    (hu : ∀ i, IsUnit (f i)) {i k : Fin L.numComponents} (hik : i ≠ k)
    (hi : (L.sublink {i}).IsUnknot) :
    ∃ (L' : Link) (f' : Fin L'.numComponents → ℤ), L'.numComponents + 1 = L.numComponents ∧
      (∀ a b (h : a ≠ b), L'.linkingNumber h = 0) ∧ (∀ a, IsUnit (f' a)) ∧
      ∀ M : OrientedHomologySphere, L.IsIntegralSurgery f M.orientation →
        L'.IsIntegralSurgery f' M.orientation := by
  obtain ⟨M₀, K, h⟩ := L.exists_isPairPresentation k (update f k 0) (update_self _ _ _)
    (fun j hj => by rw [update_of_ne hj]; exact hu j) hlk
  obtain ⟨L', k', f', hn, h', hsurg⟩ := h.exists_blowDown hik hi
  refine ⟨L', update f' k' (f k), hn, h'.linking, fun a => ?_, fun M hM => hsurg (f k) ?_⟩
  · rcases eq_or_ne a k' with rfl | ha
    · rw [update_self]; exact hu k
    · rw [update_of_ne ha]; exact h'.unit a ha
  · rwa [update_idem, update_eq_self]

end Link

/-- **Reaching the homology spheres by switches.** A function of homology spheres unchanged by
oriented homeomorphisms and by switches of self-crossings in presentations by links without
linking and with framings `±1` takes everywhere its value on the sphere. -/
theorem eq_sphere_of_selfSwitch {α : Type*} {F : OrientedHomologySphere → α}
    (hi : ∀ (M N : OrientedHomologySphere) (φ : M.carrier ≃ₜ N.carrier),
      IsTopologicallyOrientationPreserving M.orientation N.orientation φ → F M = F N)
    (hswitch : ∀ (M₁ M₂ : OrientedHomologySphere) (L₁ L₂ : Link)
      (h : L₂.numComponents = L₁.numComponents) (D : LinkDiagram) (x : Fin D.numCrossings)
      (V₁ : D.Visits L₁) (V₂ : (D.switchCrossing x).Visits L₂) (f : Fin L₁.numComponents → ℤ),
        (V₁.strand (x, false)).1 = (V₁.strand (x, true)).1 →
        (∀ y, (Fin.cast h (V₂.strand y).1, (V₂.strand y).2) =
          V₁.strand (LinkDiagram.switchVisit x y)) →
        (∀ j, L₂.shadow (Fin.cast h.symm j) = L₁.shadow j) →
        (∀ a b (hab : a ≠ b), L₁.linkingNumber hab = 0) → (∀ j, IsUnit (f j)) →
        L₁.IsIntegralSurgery f M₁.orientation →
        L₂.IsIntegralSurgery (f ∘ Fin.cast h) M₂.orientation → F M₁ = F M₂)
    (N : OrientedHomologySphere) : F N = F sphere := by
  obtain ⟨L, f, hlk, hu, hN⟩ := N.exists_splitLink_integralSurgery
  induction hn : L.numComponents using Nat.strong_induction_on generalizing N L with
  | _ n ih =>
    subst hn
    rcases Nat.eq_zero_or_pos L.numComponents with h0 | h0
    · obtain ⟨T, ψ, σ, hT, g⟩ := hN
      have : IsEmpty (Fin L.numComponents) := by rw [h0]; infer_instance
      obtain ⟨φ, -, hφ⟩ := (g.isFramedSurgeryGluing
        ⟨fun i => isEmptyElim i, fun i => isEmptyElim i,
          inferInstance⟩).exists_homeomorph_of_isEmpty
      exact (hi sphere N φ hφ).symm
    obtain ⟨L', hnum, φ, hφc, H, hgen, -⟩ := L.exists_isGeneric_selfCrossing
    obtain ⟨Φ, hΦ, -⟩ := AmbientIsotopy.exists_sphereDiffeomorph hφc
    let e : Fin L.numComponents ≃ Fin L'.numComponents := finCongr hnum.symm
    have H' : ∀ i t, φ.toFun 1 (L.curve i t) = L'.curve (e i) t := H
    obtain ⟨T, ψ, σ, hT, g⟩ := hN
    have hN' : L'.IsIntegralSurgery (f ∘ e.symm) N.orientation :=
      ⟨_, _, _, hT.transport H', g.transport H' Φ hΦ⟩
    set f₀ := f ∘ e.symm
    have hu₀ : ∀ a, IsUnit (f₀ a) := fun a => hu _
    have hlk₀ : ∀ a b (h : a ≠ b), L'.linkingNumber h = 0 := fun a b hab => by
      obtain ⟨a, rfl⟩ := e.surjective a
      obtain ⟨b, rfl⟩ := e.surjective b
      exact (Link.linkingNumber_eq_of_isotopy (L := L) (L' := L') e φ
        (fun _ => CircleReparam.id) H' fun h => hab (congrArg e h)).trans (hlk _ _ _)
    let i : Fin L'.numComponents := ⟨0, hnum.symm ▸ h0⟩
    let P : ∀ L₁ : Link, L₁.numComponents = L'.numComponents → Prop := fun L₁ e₁ =>
      ∀ M : OrientedHomologySphere, (∀ a b (h : a ≠ b), L₁.linkingNumber h = 0) →
        L₁.IsIntegralSurgery (f₀ ∘ Fin.cast e₁) M.orientation → F M = F sphere
    refine (show P L' rfl from L'.induction_selfSwitch hgen i ?_ ?_) N hlk₀ hN'
    · intro L₁ e₁ _ _ hui M hlk₁ hM
      by_cases h1 : L₁.numComponents = 1
      · obtain ⟨φ, hφ⟩ := hM.areOrientedHomeomorphic
          (Link.isIntegralSurgery_sphere_of_isUnknot h1 hui (hu₀ _))
        exact hi M sphere φ hφ
      · obtain ⟨k, hk⟩ : ∃ k, Fin.cast e₁.symm i ≠ k :=
          ⟨⟨1, by omega⟩, fun h => by simpa [i] using congrArg Fin.val h⟩
        obtain ⟨L₂, f₂, hn₂, hlk₂, hu₂, hM₂⟩ :=
          Link.exists_blowDown_integralSurgery hlk₁ (fun a => hu₀ _) hk hui
        exact ih L₂.numComponents (by omega) M L₂ f₂ hlk₂ hu₂ (hM₂ M hM) rfl
    · intro L₁ e₁ L₂ e₂ D x V₁ V₂ hx hstr _ _ hsh hsh₂ hpar hP M hlk₁ hM
      have h₂₁ : L₂.numComponents = L₁.numComponents := e₂.trans e₁.symm
      have hxx : (V₁.strand (x, false)).1 = (V₁.strand (x, true)).1 :=
        Fin.cast_injective e₁ ((hx false).trans (hx true).symm)
      have hlk₂ : ∀ a b (h : a ≠ b), L₂.linkingNumber h = 0 := fun a b hab => by
        refine Eq.trans ?_ (hlk₁ (Fin.cast h₂₁ a) (Fin.cast h₂₁ b)
          ((Fin.cast_injective h₂₁).ne hab))
        exact LinkDiagram.Visits.linkingNumber_switchCrossing V₁ V₂ h₂₁ hstr hxx
          ((Fin.cast_injective h₂₁).ne hab)
      obtain ⟨M₂, hM₂⟩ :=
        Link.exists_homologySphere_isIntegralSurgery hlk₂ (f := f₀ ∘ Fin.cast e₂) fun a => hu₀ _
      exact (hswitch M M₂ L₁ L₂ h₂₁ D x V₁ V₂ _ hxx
        (fun y => Prod.ext (Fin.ext (hstr y)) (hpar y))
        (fun j => (hsh₂ (Fin.cast e₁ j)).trans (hsh (Fin.cast e₁ j)).symm) hlk₁
        (fun a => hu₀ _) hM hM₂).trans (hP M₂ hlk₂ hM₂)

end Canon

end
