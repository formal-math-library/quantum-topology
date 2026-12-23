import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Isotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Complements
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.DiscShrink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Frame
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Narrow

/-!
# Curves and narrowed bands moved off the bend

An isotopy of the surface carries the disc of the bend off finitely many curves and off the
narrowed bands of a word. Composed with it, the collar still carries a bend over the same copy of
`ℝ² × ℝ`, over the moved plane.

## Main results

* `IsSideCollar.comp_isotopy`, `IsBentOver.comp_isotopy`: the collar composed with an isotopy;
* `exists_moved_plane`: the isotopy and the narrowing families.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

section Collar

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  {C : F × ℝ → X} {U V : Set X}

omit [IsManifold (𝓡 2) ∞ F] in
/-- A side collar precomposed with a diffeomorphism of the surface is one. -/
theorem IsSideCollar.comp_isotopy (hC : IsSideCollar C U) (ψ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) :
    IsSideCollar (fun z => C (ψ z.1, z.2)) U := by
  let D : (F × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯ (F × ℝ) :=
    ψ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)
  refine ⟨fun z => (D.isLocalDiffeomorph z).comp _ _ (hC.isLocalDiffeomorph _),
    hC.injective.comp D.injective, fun p t => hC.mem_iff _ t, hC.isOpen, hC.frontier_eq.trans ?_⟩
  ext x
  constructor
  · rintro ⟨⟨p, t⟩, ⟨-, ht : t = 0⟩, rfl⟩
    exact ⟨(ψ.symm p, t), ⟨trivial, ht⟩, by simp⟩
  · rintro ⟨⟨p, t⟩, ⟨-, ht : t = 0⟩, rfl⟩
    exact ⟨(ψ p, t), ⟨trivial, ht⟩, rfl⟩

omit [IsManifold (𝓡 2) ∞ F] in
/-- A bend over a plane is one over the moved plane for the collar precomposed with the inverse
motion. -/
theorem IsBentOver.comp_isotopy {π : EuclideanSpace ℝ (Fin 2) → F} {e : PlaneLine → X}
    {h : PlaneLine → ℝ} {B : ℝ} (H : IsBentOver C U V π e h B) (ψ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) :
    IsBentOver (fun z => C (ψ z.1, z.2)) U V (ψ.symm ∘ π) e h B :=
  { H with
    isLocalDiffeomorph_plane := fun u =>
      (H.isLocalDiffeomorph_plane u).comp _ _ (ψ.symm.isLocalDiffeomorph _)
    injective_plane := ψ.symm.injective.comp H.injective_plane
    plane := fun u => (H.plane u).trans (by simp) }

end Collar

variable [T2Space F] [CompactSpace F] [ConnectedSpace F]

/-- The disc of a bend is moved by an isotopy off finitely many curves and off bands narrowed from
those of a word along families keeping cores, signs and sense. -/
theorem exists_moved_plane {π : EuclideanSpace ℝ (Fin 2) → F}
    (hπ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ π) (hi : Injective π) (B : ℝ) {ι : Type*} [Finite ι]
    (γ : ι → SimpleClosedCurve (𝓡 2) F) (w : List (SignedBand F)) :
    ∃ (g : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) (W : List (ℝ → SignedBand F)),
      IsCompactlyIsotopicToId (𝓡 2) g ∧ (∀ i, (γ i).range ⊆ bentOutside (g ∘ π) B) ∧
      W.map (· 0) = w ∧
      (∀ A ∈ W, range (A 1).band ⊆ bentOutside (g ∘ π) B) ∧
      (∀ A ∈ W, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 2) ∞
        fun p : ℝ × (ℝ × ℝ) => (A p.1).band p.2) ∧
      (∀ A ∈ W, ∀ r, (A r).sign = (A 0).sign) ∧
      (∀ A ∈ W, ∀ r x, (A r).band (x, 0) = (A 0).band (x, 0)) ∧
      ∀ A ∈ W, ∀ o : ManifoldOrientation (𝓡 2) F, (A 0).IsPositive o → ∀ r, (A r).IsPositive o := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  -- a point off all the curves and a compact neighbourhood of it
  let δ : ι ⊕ Fin w.length → SimpleClosedCurve (𝓡 2) F := Sum.elim γ fun j => w[j].core
  obtain ⟨p, hp⟩ := exists_notMem_iUnion_range δ
  have hcl : IsClosed (⋃ i, (δ i).range) := isClosed_iUnion_of_finite fun i => by
    rw [SimpleClosedCurve.range, ← (δ i).periodic.image_Icc one_pos 0]
    exact (isCompact_Icc.image (δ i).contMDiff_toFun.continuous).isClosed
  obtain ⟨K, hKn, hKsub, hK⟩ := local_compact_nhds (hcl.isOpen_compl.mem_nhds
    (by simpa using hp : p ∈ (⋃ i, (δ i).range)ᶜ))
  -- every band is narrowed off the neighbourhood
  have hnarrow : ∀ j : Fin w.length, ∃ v, 0 < v ∧ (w[j]).band '' strip v ⊆ Kᶜ := fun j => by
    obtain ⟨v, hv, -, hsub⟩ := ((w[j]).isAnnularBand.isBandOn (w := 1) one_pos).exists_image_subset
      hK.isClosed.isOpen_compl fun x hx => hKsub hx (mem_iUnion.2 ⟨.inr j, x, rfl⟩)
    exact ⟨v, hv, hsub⟩
  choose v hv hvK using hnarrow
  choose Bf hs hsign h0 hcore hrange hpos using fun j : Fin w.length =>
    SignedBand.exists_narrowing w[j] (hv j)
  obtain ⟨G, hG, hGsub⟩ := exists_isIsotopicToIdIn_image_subset hπ hi (Real.sqrt (|B + 2|))
    isOpen_interior (mem_interior_iff_mem_nhds.2 hKn)
  obtain ⟨g, rfl⟩ := hG.exists_diffeomorph
  have hKO : ∀ x, x ∉ K → x ∈ bentOutside (g ∘ π) B := by
    rintro x hx ⟨u, hu, rfl⟩
    refine hx (interior_subset (hGsub ⟨π u, ⟨u, ?_, rfl⟩, rfl⟩))
    rw [mem_closedBall_zero_iff]
    exact (Real.le_sqrt (norm_nonneg u) (abs_nonneg _)).2
      ((show ‖u‖ ^ 2 ≤ B + 2 from hu).trans (le_abs_self _))
  refine ⟨g, List.ofFn Bf, hG.isCompactlyIsotopicToId, fun i x hx => hKO x fun hxK =>
    hKsub hxK (mem_iUnion.2 ⟨.inl i, hx⟩), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.map_ofFn, show (fun A : ℝ → SignedBand F => A 0) ∘ Bf = fun j => w[j] from
      funext h0]
    exact List.ofFn_getElem
  all_goals
    simp only [List.forall_mem_ofFn_iff]
  · exact fun j => (hrange j).trans fun x hx => hKO x fun hxK => hvK j hx hxK
  · exact hs
  · exact fun j r => (hsign j r).trans (hsign j 0).symm
  · exact fun j r x => (hcore j r x).trans (hcore j 0 x).symm
  · exact fun j o ho r => hpos j o (h0 j ▸ ho) r

end Canon
