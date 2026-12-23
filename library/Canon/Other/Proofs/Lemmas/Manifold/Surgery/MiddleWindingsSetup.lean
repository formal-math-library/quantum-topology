import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShiftedSetup
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagSimplices
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.MiddleTwist

/-!
# Twisted windings at the cores of a surgery

At a setup of a surgery the meridian of each component of the link tends to the shifted core of its
torus. So where the values on the incidences of the flags into the cores are linking values, away
from the zeros of that component some winding round a dual cycle at that core has a non-trivial
character.

## Main results

* `Canon.Link.IsShiftedSetup.exists_windingSum_exponentChar_ne_one`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Canon.SolidTorusCore

namespace Canon.Link.IsShiftedSetup

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [Nonempty M] {L U : Link} {T T' : SmoothTriangulation 3 M}
  {o : ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {δ : Fin L.numComponents → ℝ}
  {τU : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {Q : Fin L.numComponents ⊕ Fin U.numComponents → Finset (Fin T.numVertices)}
  {f : Fin L.numComponents ⊕ Fin U.numComponents → C(ℝ, ℂ)}
  {c : Fin L.numComponents ⊕ Fin U.numComponents → ℝ × ℝ → ℂ} {h g : M ≃ₜ M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)}

open Classical in
/-- The meridian of a component twists the winding of linking values round a dual cycle at its
shifted core. -/
theorem exists_windingSum_exponentChar_ne_one (S : IsShiftedSetup δ ψ σ τU T Q f c h g)
    (gl : L.IsSurgeryGluing o (fun i q => τ i (q.1, squeeze (δ i) q.2)) ψ
      (fun i q => σ i (q.1, squeeze (δ i) q.2)))
    (hF : T.IsFlagSubdivision T' F) (hor : IsOrientableManifold 3 M)
    (hb : manifoldBoundary 3 M = ∅) {C : Finset (Fin T.numVertices)}
    (hcard : ∀ s ∈ T.complex.faces, s ⊆ C → s.card ≤ 2) (j : Fin L.numComponents)
    (hjC : Q (Sum.inl j) ⊆ C)
    (hclosed : ∀ s ∈ T.complex.faces, s ⊆ C → (s ∩ Q (Sum.inl j)).Nonempty → s ⊆ Q (Sum.inl j))
    {φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hφ : IsIsotopicToIdIn (𝓡 3) (T.simplex C)ᶜ φ)
    (e : ↥(L.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ) (he : ∀ q, (e q : M) = φ (g (ψ q)))
    {W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    {θ : ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    (hW : ∀ s ∈ T.complex.faces, ∀ (x y : ↥(T.simplex C)ᶜ) (γ : Path x y),
      (∀ t, (γ t : M) ∈ T.simplex s) → ∀ i, W x y i =
        -L.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) + θ y i - θ x i)
    {bf : EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
      (fun s => ¬s.1 ⊆ C) 3 → ↥(T.simplex C)ᶜ}
    (hbf : ∀ r, (bf r : M) = T'.extend (simplexBarycentre (EndingFlag.simplexOf F r)))
    {G : EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1) (fun s => ¬s.1 ⊆ C) 3 →
      EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1) (fun s => ¬s.1 ⊆ C) 3 →
        Fin L.numComponents → ℤ}
    (hG : ∀ r s, r.first.1 ⊆ Q (Sum.inl j) → EndingFlag.incidence r s ≠ 0 →
      G r s = -W (bf s) (bf r))
    (hG₀ : ∀ r s, r.first.1 ⊆ Q (Sum.inl j) → EndingFlag.incidence r s ≠ 0 →
      EndingFlag.restFaces (face := fun s : {s // s ∈ T.complex.faces} => s.1) r =
        EndingFlag.restFaces s → G r s = 0)
    {κ : Type} {k : κ → ℕ} {d : κ → ℕ → Finset (Fin T.numVertices)}
    (hgen : ∀ k₀ d₀, IsDualCycle T.complex.faces C k₀ d₀ → ∃ l, k l = k₀ ∧ d l = d₀)
    {b t : κ → ℕ → {s // s ∈ T.complex.faces}} (hbd : ∀ l i, (b l i).1 = d l i ∩ d l (i + 1))
    (htd : ∀ l i, (t l i).1 = d l i)
    {u : Fin L.numComponents → ℂ} (hu : Complex.exp (2 * u j) ≠ 1) :
    ∃ q, d q 0 ∩ C ⊆ Q (Sum.inl j) ∧
      ∀ g' : {s // s ∈ T.complex.faces} → {s // s ∈ T.complex.faces} → Fin L.numComponents → ℤ,
        EndingFlag.IsStepValue (face := fun s : {s // s ∈ T.complex.faces} => s.1)
          (Q (Sum.inl j)) G g' →
        exponentChar u (EndingFlag.windingSum g' (k q) (b q) (t q)) ≠ 1 := by
  have hlast : ∀ r, (bf r : M) ∈ T.simplex r.last.1 := fun r => by
    have hrange : ∀ s : {s // s ∈ T.complex.faces}, ∃ v, F v = s.1 := fun s => hF.exists_vertex s.2
    have hne := EndingFlag.simplexOf_nonempty (face := fun s : {s // s ∈ T.complex.faces} => s.1)
      hrange (f := r)
    have hA : EndingFlag.simplexOf F r ∈ T'.complex.faces := hF.mem_faces_iff.2
      ⟨hne, fun u hu v hv => EndingFlag.subset_or_subset_of_mem hu hv⟩
    rw [hbf r, hF.simplex_eq, T'.toTriangulation.extend_apply
      ⟨_, mem_iUnion₂.2 ⟨_, hA, simplexBarycentre_mem_closedSimplex hne⟩⟩,
      Triangulation.mem_simplex_iff_weights]
    simpa [Triangulation.weights] using closedSimplex_mono
      (fun v hv => Finset.mem_filter.2
        ⟨Finset.mem_univ v, (EndingFlag.first_subset_of_mem hv).2⟩)
      (simplexBarycentre_mem_closedSimplex hne)
  -- the circles of the discs of the tube, and their limit on the core
  have hsolid : Continuous fun q : ℝ × ℂ => σ j (q.1, squeeze (δ j) q.2) :=
    continuous_iff_continuousAt.2 fun q =>
      (gl.solid_localDiffeomorph j q).contMDiffAt.continuousAt
  let Γ : C(ℝ × ℝ, M) := ⟨fun p => φ (g (σ j (p.2, squeeze (δ j) (p.1 : ℂ)))),
    φ.continuous.comp (g.continuous.comp (hsolid.comp
      (continuous_snd.prodMk (Complex.continuous_ofReal.comp continuous_fst))))⟩
  -- linking values in a simplex change sign with the direction
  have hGW : ∀ r s, r.first.1 ⊆ Q (Sum.inl j) → EndingFlag.incidence r s ≠ 0 →
      G r s = W (bf r) (bf s) := fun r s hr hrs => by
    have : IsTrans {s // s ∈ T.complex.faces} fun r s => r.1 ⊂ s.1 :=
      ⟨fun _ _ _ h h' => h.trans h'⟩
    have hr' : (bf r : M) ∈ T.simplex s.last.1 := (Triangulation.mem_simplex_iff_weights _).2
      (closedSimplex_mono ((EndingFlag.first_last_of_incidence hrs).2.elim
        (fun e => e ▸ subset_rfl) (·.subset))
        ((Triangulation.mem_simplex_iff_weights _).1 (hlast r)))
    rw [hG r s hr hrs, neg_eq_iff_add_eq_zero,
      SmoothTriangulation.IsFlagSubdivision.linkingValues_add hW s.last.2 (hlast s) hr' (hlast s)]
    simpa using SmoothTriangulation.IsFlagSubdivision.linkingValues_add hW s.last.2 (hlast s)
      (hlast s) (hlast s)
  refine hF.exists_windingSum_exponentChar_ne_one hor hb hcard hjC hclosed e hW bf hlast hGW hG₀
    hgen hbd htd gl.tubes j Γ (fun t => ?_) (fun r t hr hx => ?_) hu
  · have hcore : g (σ j (t, squeeze (δ j) 0)) = h (σ j (t, 0)) := by
      have h₁ := S.tori_apply_tube j t 0
      have h₂ := S.apply_tube (Sum.inl j) t 0
      simp only [coresLinkTubes, Sum.elim_inl, squeeze_zero] at h₁ h₂ ⊢
      rw [h₁, h₂]
    have hmem : h (σ j (t, 0)) ∈ T.simplex (Q (Sum.inl j)) :=
      S.image_core j ▸ mem_image_of_mem h ⟨t, rfl⟩
    have hfix : h (σ j (t, 0)) ∉ (T.simplex C)ᶜ := fun hn => hn
      ((Triangulation.mem_simplex_iff_weights _).2 (closedSimplex_mono hjC
        ((Triangulation.mem_simplex_iff_weights _).1 hmem)))
    show φ (g (σ j (t, squeeze (δ j) ((0 : ℝ) : ℂ)))) ∈ T.simplex (Q (Sum.inl j))
    rw [Complex.ofReal_zero, hcore, hφ.apply_of_notMem hfix]
    exact hmem
  · rw [he]
    have e' := gl.gluing j t 0 r hr
    simp only [show unitPoint 0 = 1 by simp [unitPoint], mul_one] at e'
    exact congrArg (fun x => φ (g x)) e'.symm

end Canon.Link.IsShiftedSetup

end
