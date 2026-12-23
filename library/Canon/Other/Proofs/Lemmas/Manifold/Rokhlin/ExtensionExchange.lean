import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Defs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedTubes

/-!
# A gluing of a manifold followed by a gluing of an extension

A surgery gluing of `M` along a link and tubes around further components give a surgery gluing of a
manifold `N` along the whole link, from which one returns to `M` by the exchange along the new
solid tori of the further components.

## Main results

* `Canon.SpatialFramedLink.IsExtension.exists_gluing`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

/-- Numbering tubes anew keeps the cores. -/
theorem tubeCores_comp_equiv {X : Type*} {n m : ℕ} (T : Fin n → ℝ × ℂ → X) (π : Fin m ≃ Fin n) :
    tubeCores (T ∘ π) = tubeCores T :=
  π.surjective.iUnion_comp fun i => range fun t => T i (t, 0)

namespace IsSurgeryExchange

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {n m : ℕ}
  {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
  {τ : Fin n → ℝ × ℂ → M} {σ : Fin n → ℝ × ℂ → N} {ψ : M → N}

/-- The tubes of an exchange may be numbered in any way. -/
theorem reindex (h : IsSurgeryExchange o o' τ σ ψ) (π : Fin m ≃ Fin n) :
    IsSurgeryExchange o o' (τ ∘ π) (σ ∘ π) ψ := by
  have hc := tubeCores_comp_equiv τ π
  refine
    { source_tubes := ?_
      target_tubes := ?_
      isLocalDiffeomorphAt := hc ▸ h.isLocalDiffeomorphAt
      injOn := hc ▸ h.injOn
      image_compl := by rw [hc, tubeCores_comp_equiv σ π]; exact h.image_compl
      preservesOrientation := hc ▸ h.preservesOrientation
      exchange := fun i => h.exchange (π i) }
  · exact ⟨fun i => h.source_tubes.isLocalDiffeomorph (π i), fun i => h.source_tubes.periodic (π i),
      fun i j p q e => ⟨π.injective (h.source_tubes.eq_imp _ _ p q e).1,
        (h.source_tubes.eq_imp _ _ p q e).2⟩⟩
  · exact ⟨fun i => h.target_tubes.isLocalDiffeomorph (π i), fun i => h.target_tubes.periodic (π i),
      fun i j p q e => ⟨π.injective (h.target_tubes.eq_imp _ _ p q e).1,
        (h.target_tubes.eq_imp _ _ p q e).2⟩⟩

end IsSurgeryExchange

namespace SpatialFramedLink

variable {M : ClosedOrientedManifold 3} {F G : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → M.carrier}

/-- An extension `G` of a link with a gluing of `M` has a gluing of some `N` along tubes with its
framings, and an exchange along some of the new solid tori leads from `N` back to `M`. -/
theorem IsExtension.exists_gluing {e : Fin F.numComponents ↪ Fin G.numComponents}
    (he : F.IsExtension G e) (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing M.orientation τ ψ σ) :
    ∃ (N : ClosedOrientedManifold 3) (τG : Fin G.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (ψG : SphereThree → N.carrier) (σG : Fin G.numComponents → ℝ × ℂ → N.carrier) (n : ℕ)
      (f : Fin n → Fin G.numComponents) (θ : Fin n → ℝ × ℂ → M.carrier) (φ : N.carrier → M.carrier),
      G.toLink.HasTubeFramings τG G.framingNumber ∧
      G.toLink.IsSurgeryGluing N.orientation τG ψG σG ∧
      IsSurgeryExchange N.orientation M.orientation (σG ∘ f) θ φ ∧
      (∀ a, a ∈ range f ↔ a ∉ range e) ∧
      ∀ q ∉ G.toLink.sphereImage, φ (ψG q) = ψ q := by
  classical
  have : Nonempty SphereThree := ⟨SphereThree.northPole⟩
  have hfr : ∀ i, G.framingNumber (e i) = F.framingNumber i := fun i => by
    simp only [framingNumber, funext fun ε => funext fun t =>
      show G.pushOff (e i) ε t = F.pushOff i ε t by simp only [pushOff, (he i).1, (he i).2],
      (he i).1]
  obtain ⟨τ', hτ'⟩ := G.exists_hasTubeFramings
  let S := {a : Fin G.numComponents // a ∉ range e}
  let n := Fintype.card S
  let f : Fin n → Fin G.numComponents := fun j => ((Fintype.equivFin S).symm j).1
  have hf : ∀ a, a ∈ range f ↔ a ∉ range e := fun a =>
    ⟨by rintro ⟨j, rfl⟩; exact ((Fintype.equivFin S).symm j).2,
      fun ha => ⟨Fintype.equivFin S ⟨a, ha⟩, by simp [f]⟩⟩
  have hfinj : Injective f := Subtype.val_injective.comp (Fintype.equivFin S).symm.injective
  have hef : ∀ i j, e i ≠ f j := fun i j h => ((hf _).1 ⟨j, rfl⟩) ⟨i, h⟩
  have hbij : Bijective (Sum.elim e f) :=
    ⟨e.injective.sumElim hfinj hef, fun a => by
      by_cases ha : a ∈ range e
      · obtain ⟨i, rfl⟩ := ha; exact ⟨.inl i, rfl⟩
      · obtain ⟨j, rfl⟩ := (hf a).2 ha; exact ⟨.inr j, rfl⟩⟩
  let π : Fin (F.numComponents + n) ≃ Fin G.numComponents :=
    finSumFinEquiv.symm.trans (Equiv.ofBijective _ hbij)
  have hA := g.tubes.isTubeSystem_toSphereThree
  have hB : IsTubeSystem fun j p => toSphereThree (τ' (f j) p) :=
    { isLocalDiffeomorph := fun j => hτ'.1.isTubeSystem_toSphereThree.isLocalDiffeomorph (f j)
      periodic := fun j => hτ'.1.isTubeSystem_toSphereThree.periodic (f j)
      eq_imp := fun i j p q h =>
        ⟨hfinj (hτ'.1.isTubeSystem_toSphereThree.eq_imp _ _ p q h).1,
          (hτ'.1.isTubeSystem_toSphereThree.eq_imp _ _ p q h).2⟩ }
  have hAB : Disjoint (tubeCores fun i p => toSphereThree (τ i p))
      (tubeCores fun j p => toSphereThree (τ' (f j) p)) := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, t, h⟩ := mem_iUnion.1 hx'
    have h' := toSphereThree_injective h
    rw [hτ'.1.core, g.tubes.core, ← (he i).1] at h'
    exact hef i j (G.eq_imp _ _ _ _ h').1.symm
  obtain ⟨δ, δ', hδ, hδ', hd⟩ := hA.exists_shrink_disjoint hB hAB
  have h₁ := g.isSurgeryExchange.shrink hδ
  have hB' := hB.shrink hδ'
  have hout : ∀ j (q : ℝ × ℂ), toSphereThree (τ' (f j) (q.1, squeeze δ' q.2)) ∉
      tubeCores fun i (p : ℝ × ℂ) => toSphereThree (τ i (p.1, squeeze δ p.2)) := fun j q hm => by
    obtain ⟨i, s, h⟩ := mem_iUnion.1 hm
    exact hd i j _ _ h
  have hθ := hB'.comp (f := ψ) (fun j q => hout j q)
    (fun x hx => h₁.isLocalDiffeomorphAt x hx) h₁.injOn
  obtain ⟨N, ρ, χ, h₂⟩ := hθ.exists_isSurgeryExchange M.orientation
  have hdis : ∀ i j (p q : ℝ × ℂ),
      σ i (p.1, squeeze δ p.2) ≠ ψ (toSphereThree (τ' (f j) (q.1, squeeze δ' q.2))) := by
    intro i j p q h
    by_cases hp : p.2 = 0
    · refine h₁.notMem_tubeCores (hout j q) (mem_iUnion.2 ⟨i, p.1, ?_⟩)
      simp only [← h, hp]
    · obtain ⟨p', hp', h'⟩ := h₁.exists_eq i hp
      exact hd i j p' q (h₁.injOn (mt h₁.source_tubes.mem_tubeCores_iff.1 hp') (hout j q)
        (h'.symm.trans h))
  have h₃ := h₁.trans_of_disjoint h₂ hdis
  set T := fun a p => toSphereThree
    ((Fin.append (fun i (p : ℝ × ℂ) => τ i (p.1, squeeze δ p.2))
      fun j p => τ' (f j) (p.1, squeeze δ' p.2)) (π.symm a) p) with hT
  have hsrc : Fin.append (fun i (p : ℝ × ℂ) => toSphereThree (τ i (p.1, squeeze δ p.2)))
      (fun j => invFunOn ψ (tubeCores fun i (p : ℝ × ℂ) =>
        toSphereThree (τ i (p.1, squeeze δ p.2)))ᶜ ∘
          ψ ∘ fun p => toSphereThree (τ' (f j) (p.1, squeeze δ' p.2))) ∘ π.symm = T := by
    funext a p
    simp only [hT, comp_apply]
    induction π.symm a using Fin.addCases with
    | left i => simp only [Fin.append_left]
    | right j =>
      simp only [Fin.append_right, comp_apply]
      exact h₁.injOn.leftInvOn_invFunOn (hout j p)
  have G₃ := h₃.reindex π.symm
  rw [hsrc] at G₃
  let τG : Fin G.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun a =>
    (Fin.append (fun i (p : ℝ × ℂ) => τ i (p.1, squeeze δ p.2))
      fun j p => τ' (f j) (p.1, squeeze δ' p.2)) (π.symm a)
  have hτF := hτ.shrink (δ := fun _ => δ) fun _ => hδ
  have hτK := hτ'.shrink (δ := fun _ => δ') fun _ => hδ'
  have hπl : ∀ i, π (Fin.castAdd n i) = e i := fun i => by simp [π]
  have hπr : ∀ j, π (Fin.natAdd F.numComponents j) = f j := fun j => by simp [π]
  have htube : G.toLink.HasTubeFramings τG G.framingNumber := by
    have hsys : ∀ a b p q, τG a p = τG b q → a = b ∧ p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k :=
      fun a b p q h => G₃.source_tubes.eq_imp a b p q (congrArg toSphereThree h)
    have key : ∀ a, (∃ i, a = e i ∧ τG a = fun p => τ i (p.1, squeeze δ p.2)) ∨
        ∃ j, a = f j ∧ τG a = fun p => τ' (f j) (p.1, squeeze δ' p.2) := fun a => by
      obtain ⟨b, rfl⟩ := π.surjective a
      simp only [τG, Equiv.symm_apply_apply]
      induction b using Fin.addCases with
      | left i => exact .inl ⟨i, hπl i, by simp⟩
      | right j => exact .inr ⟨j, hπr j, by simp⟩
    refine ⟨⟨fun a => ?_, fun a => ?_, fun a => ?_, hsys, fun a => ?_⟩, fun a => ?_⟩
    all_goals rcases key a with ⟨i, rfl, h⟩ | ⟨j, rfl, h⟩ <;> simp only [h]
    · exact hτF.1.smooth i
    · exact hτK.1.smooth (f j)
    · exact hτF.1.periodic i
    · exact hτK.1.periodic (f j)
    · exact hτF.1.deriv_bijective i
    · exact hτK.1.deriv_bijective (f j)
    · exact fun t => (hτF.1.core i t).trans (congrFun (he i).1 t).symm
    · exact hτK.1.core (f j)
    · simp only [(he i).1, hfr]; exact hτF.2 i
    · exact hτK.2 (f j)
  have : Nonempty M.carrier := ⟨ψ SphereThree.northPole⟩
  refine ⟨N, τG, χ ∘ ψ, _, n, f, fun j => ψ ∘ fun p => toSphereThree (τ' (f j) (p.1, squeeze δ' p.2)),
    invFunOn χ (tubeCores fun j => ψ ∘ fun p : ℝ × ℂ =>
      toSphereThree (τ' (f j) (p.1, squeeze δ' p.2)))ᶜ, htube,
    htube.1.isSurgeryGluing_of_isSurgeryExchange G₃, ?_, hf, fun q hq => ?_⟩
  · have hfT : (Fin.append (fun i => χ ∘ fun p : ℝ × ℂ => σ i (p.1, squeeze δ p.2)) ρ ∘ π.symm) ∘ f
        = ρ := funext fun j => by
      simp only [comp_apply]
      rw [π.symm_apply_eq.2 (hπr j).symm, Fin.append_right]
    rw [hfT]
    exact h₂.symm
  · have hq' : q ∉ tubeCores T := by rwa [htube.1.tubeCores_toSphereThree]
    rw [← hsrc, tubeCores_comp_equiv, tubeCores_append,
      mem_union, not_or] at hq'
    refine h₂.injOn.leftInvOn_invFunOn fun hm => hq'.2 ?_
    obtain ⟨j, t, h⟩ := mem_iUnion.1 hm
    refine mem_iUnion.2 ⟨j, t, ?_⟩
    simp only [comp_apply]
    rw [show ψ (toSphereThree (τ' (f j) ((t, (0 : ℂ)).1, squeeze δ' (t, (0 : ℂ)).2))) = ψ q from h]
    exact h₁.injOn.leftInvOn_invFunOn hq'.1

end SpatialFramedLink

end Canon

end
