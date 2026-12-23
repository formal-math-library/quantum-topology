import Canon.Lemmas.Bordism.GluingAssoc
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.GlueHomology
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.GlueSystem

/-!
# Diffeomorphisms of one piece of a gluing

A positive diffeomorphism of bordisms which fixes the outgoing ends extends, up to homotopy, to
gluings of them with one bordism; in particular two gluings of the same pieces are diffeomorphic.
A piece of a connected gluing along a connected seam is connected.

## Main results

* `SimplyConnectedFour.exists_diffeomorph_of_isGluing`: the extension.
* `SimplyConnectedFour.exists_diffeomorph_of_isGluing_right`: the same for the second pieces.
* `SimplyConnectedFour.exists_diffeomorph_assoc`: the two bracketings of three pieces.
* `SimplyConnectedFour.connectedSpace_right_of_isGluing`: connected pieces.
-/

open Set Function Filter Topology Manifold
open BordismB (IsGluing)
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

variable {m : ℕ} {A A' L C : BordismB.ClosedOrientedManifold m} {X : BordismB A L}
  {X' : BordismB A' L} {Y : BordismB L C} {Z : BordismB A C} {Z' : BordismB A' C}
  {j₁ : X.carrier → Z.carrier} {j₂ : Y.carrier → Z.carrier} {j₁' : X'.carrier → Z'.carrier}
  {j₂' : Y.carrier → Z'.carrier}

/-- **Extending a diffeomorphism of one piece**: up to homotopy, a positive diffeomorphism of the
first pieces which fixes their outgoing ends is the restriction of one of the gluings, exactly
off the collar of the seam. -/
theorem exists_diffeomorph_of_isGluing (h : IsGluing X Y Z j₁ j₂) (h' : IsGluing X' Y Z' j₁' j₂')
    (χ : X.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X'.carrier)
    (hχ : X.orientation.Preserves X'.orientation χ) (hout : ∀ y, χ (X.outEnd y) = X'.outEnd y) :
    ∃ F : Z.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ Z'.carrier,
      Z.orientation.Preserves Z'.orientation F ∧
      ((⟨F, F.continuous⟩ : C(Z.carrier, Z'.carrier)).comp ⟨j₁, h.continuous_left⟩).Homotopic
        ((⟨j₁', h'.continuous_left⟩ : C(X'.carrier, Z'.carrier)).comp ⟨χ, χ.continuous⟩) ∧
      (∀ y, F (j₂ y) = j₂' y) ∧
      ∀ x, χ x ∉ range X'.outCollar → F (j₁ x) = j₁' (χ x) := by
  have hd : IsDiffeoOff X X' ∅ ∅ χ :=
    ⟨fun x _ => χ.isLocalDiffeomorph x, fun x _ => hχ x, χ.injective.injOn, by
      rw [compl_empty, compl_empty, image_univ]
      exact χ.surjective.range_eq⟩
  obtain ⟨Φ, ε, hε, hΦ, hc, hfix, -, hhom⟩ := hd.exists_straighten isClosed_empty
    X.isLocalDiffeomorph_outCollar X.injective_outCollar X'.isLocalDiffeomorph_outCollar
    X'.injective_outCollar (Manifold.Orientation.neg_preserves_iff.2 X'.reverses_outCollar)
    (fun _ => notMem_empty _) hout
  have hD := (hd.comp_left Φ hΦ).desc (isDiffeoOff_id Y) h h' isClosed_empty isClosed_empty
    (fun _ => notMem_empty _) (fun _ => notMem_empty _) hε hc (fun _ _ => rfl)
  have hagree : ∀ y, (j₁' ∘ Φ ∘ χ) (X.outCollar (halfLineMk 0, y)) =
      (j₂' ∘ id) (Y.inCollar (halfLineMk 0, y)) := fun y => by
    simp only [comp_apply, id]
    rw [hc _ (by rw [halfLineCoord_mk_of_nonneg le_rfl]; exact hε)]
    exact h'.seam y
  simp only [image_empty, union_empty] at hD
  have hloc : IsLocalDiffeomorph (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞
      (h.desc (j₁' ∘ Φ ∘ χ) (j₂' ∘ id)) := fun z => hD.isLocalDiffeomorphAt z (notMem_empty z)
  have hbij : Bijective (h.desc (j₁' ∘ Φ ∘ χ) (j₂' ∘ id)) :=
    ⟨fun z z' he => hD.injOn (notMem_empty z) (notMem_empty z') he, fun z' => by
      obtain ⟨z, -, hz⟩ : z' ∈ h.desc (j₁' ∘ Φ ∘ χ) (j₂' ∘ id) '' ∅ᶜ := by
        rw [hD.image_eq]
        exact notMem_empty z'
      exact ⟨z, hz⟩⟩
  refine ⟨hloc.diffeomorphOfBijective hbij, fun z => hD.preservesAt z (notMem_empty z), ?_,
    h.desc_right hagree, fun x hx => (h.desc_left _ _ x).trans (congrArg j₁' (hfix _ hx))⟩
  have key : ((⟨j₁', h'.continuous_left⟩ : C(X'.carrier, Z'.carrier)).comp
      ((⟨Φ, Φ.continuous⟩ : C(X'.carrier, X'.carrier)).comp ⟨χ, χ.continuous⟩)).Homotopic
      ((⟨j₁', h'.continuous_left⟩ : C(X'.carrier, Z'.carrier)).comp ⟨χ, χ.continuous⟩) :=
    ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl _)
      (by simpa using ContinuousMap.Homotopic.comp hhom (ContinuousMap.Homotopic.refl _))
  convert key using 1
  exact ContinuousMap.ext fun x => h.desc_left _ _ x

/-- **Extending a diffeomorphism of the second piece**: up to homotopy, a positive diffeomorphism
of the second pieces which fixes their incoming ends is the restriction of one of the gluings. -/
theorem exists_diffeomorph_of_isGluing_right {C' : BordismB.ClosedOrientedManifold m}
    {V : BordismB A L} {U : BordismB L C} {U' : BordismB L C'} {S : BordismB A C}
    {S' : BordismB A C'} {i₁ : V.carrier → S.carrier} {i₂ : U.carrier → S.carrier}
    {i₁' : V.carrier → S'.carrier} {i₂' : U'.carrier → S'.carrier}
    (h : IsGluing V U S i₁ i₂) (h' : IsGluing V U' S' i₁' i₂')
    (χ : U.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ U'.carrier)
    (hχ : U.orientation.Preserves U'.orientation χ) (hin : ∀ y, χ (U.inEnd y) = U'.inEnd y) :
    ∃ F : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ S'.carrier,
      S.orientation.Preserves S'.orientation F ∧
      ((⟨F, F.continuous⟩ : C(S.carrier, S'.carrier)).comp ⟨i₂, h.continuous_right⟩).Homotopic
        ((⟨i₂', h'.continuous_right⟩ : C(U'.carrier, S'.carrier)).comp ⟨χ, χ.continuous⟩) ∧
      (∀ v, F (i₁ v) = i₁' v) ∧
      ∀ u, χ u ∉ range U'.inCollar → F (i₂ u) = i₂' (χ u) := by
  obtain ⟨F, hF, hh, heq, hoff⟩ := exists_diffeomorph_of_isGluing h.reverse h'.reverse χ
    (Manifold.Orientation.preserves_neg_neg_iff.2 hχ) hin
  exact ⟨F, Manifold.Orientation.preserves_neg_neg_iff.1 hF, hh, heq, hoff⟩

/-- **Three pieces**: the two bracketings of three bordisms are diffeomorphic, by a map which is,
up to homotopy, the identity of each of the first two pieces. -/
theorem exists_diffeomorph_assoc {A L N C : BordismB.ClosedOrientedManifold 3}
    (X : BordismB A L) (Y : BordismB L N) (V : BordismB N C) :
    ∃ F : (BordismB.glue (BordismB.glue X Y) V).carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯
        (BordismB.glue X (BordismB.glue Y V)).carrier,
      (BordismB.glue (BordismB.glue X Y) V).orientation.Preserves
        (BordismB.glue X (BordismB.glue Y V)).orientation F ∧
      ((⟨F, F.continuous⟩ : C(_, _)).comp
        ((inlMap (BordismB.glue X Y) V).comp (inlMap X Y))).Homotopic
          (inlMap X (BordismB.glue Y V)) ∧
      ∀ y, F (BordismB.glueInl (BordismB.glue X Y) V (BordismB.glueInr X Y y)) =
        BordismB.glueInr X (BordismB.glue Y V) (BordismB.glueInl Y V y) := by
  have h := (BordismB.isGluing_glue X Y).assoc (BordismB.isGluing_glue Y V)
    (BordismB.isGluing_glue (BordismB.glue X Y) V)
  obtain ⟨F, hF, hh, heq, -⟩ := exists_diffeomorph_of_isGluing h
    (BordismB.isGluing_glue X (BordismB.glue Y V))
    (Diffeomorph.refl (𝓡∂ 4) X.carrier ∞) (Manifold.Orientation.Preserves.id _) fun _ => rfl
  exact ⟨F, hF, hh, fun y =>
    (congrArg F ((BordismB.isGluing_glue Y V).desc_left _ _ y).symm).trans (heq _)⟩

/-- The second piece of a connected gluing along a connected seam is connected. -/
theorem connectedSpace_right_of_isGluing [ConnectedSpace Z.carrier] [ConnectedSpace L.carrier]
    (h : IsGluing X Y Z j₁ j₂) : ConnectedSpace Y.carrier := by
  obtain ⟨y₀⟩ : Nonempty L.carrier := inferInstance
  have : Nonempty Y.carrier := ⟨Y.inEnd y₀⟩
  have key : ∀ U : Set Y.carrier, IsClopen U → Y.inEnd y₀ ∈ U → U = univ := by
    intro U hU h0
    have hL : ∀ y, Y.inEnd y ∈ U := fun y =>
      eq_univ_iff_forall.1 ((isClopen_iff.1 (hU.preimage Y.inEnd.continuous)).resolve_left
        fun he => (eq_empty_iff_forall_notMem.1 he) y₀ h0) y
    let R : Set Z.carrier := range j₁ ∪ j₂ '' U
    have hR : IsClosed R :=
      ((isCompact_range h.continuous_left).union
        (hU.1.isCompact.image h.continuous_right)).isClosed
    have hRc : R = (j₂ '' Uᶜ)ᶜ := by
      ext z
      constructor
      · rintro (⟨u, rfl⟩ | ⟨v, hv, rfl⟩) ⟨w, hw, he⟩
        · obtain ⟨y, -, h2⟩ := (h.eq_iff _ _).1 he.symm
          exact hw (h2 ▸ hL y)
        · exact hw (h.injective_right he ▸ hv)
      · intro hz
        rcases h.exists_eq z with ⟨w, rfl⟩ | ⟨w, rfl⟩
        · exact Or.inl ⟨w, rfl⟩
        · exact Or.inr ⟨w, not_not.1 fun hw => hz ⟨w, hw, rfl⟩, rfl⟩
    have hR' : IsClopen R := ⟨hR, hRc ▸
      (hU.compl.1.isCompact.image h.continuous_right).isClosed.isOpen_compl⟩
    have huniv : R = univ := (isClopen_iff.1 hR').resolve_left
      (Nonempty.ne_empty ⟨j₂ (Y.inEnd y₀), Or.inr ⟨_, h0, rfl⟩⟩)
    refine eq_univ_of_forall fun w => not_not.1 fun hw => ?_
    exact (hRc ▸ huniv ▸ mem_univ (j₂ w) : j₂ w ∈ (j₂ '' Uᶜ)ᶜ) ⟨w, hw, rfl⟩
  have : PreconnectedSpace Y.carrier := preconnectedSpace_iff_clopen.2 fun U hU => by
    by_cases h0 : Y.inEnd y₀ ∈ U
    · exact Or.inr (key U hU h0)
    · exact Or.inl (compl_univ_iff.1 (key Uᶜ hU.compl h0))
  exact ⟨inferInstance⟩

end SimplyConnectedFour
