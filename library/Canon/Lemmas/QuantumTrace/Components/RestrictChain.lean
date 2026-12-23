import Canon.QuantumTrace.HiattChange
import Canon.Lemmas.Topology.Isotopy
import Canon.Lemmas.QuantumTrace.Components.Restrict
import Canon.Lemmas.QuantumTrace.Components.SubLabelling

/-!
# Coordinate changes of Hiatt restrict to the open and closed parts of the surface

Let `θ` be a coordinate change of Hiatt from an ideal triangulation `T'` to an ideal
triangulation `T` of a surface `S` (`Skein.IsHiattChange`), and let `U` be an open and closed
part of `S`.  Every step of a sequence of ideal triangulations leading from `T` to `T'` keeps
`U`: a diagonal exchange takes place in `U` or outside it, and an isotopy of the surface maps
`U` onto itself.  So the restrictions of `T` and `T'` to `U` are joined by a sequence of diagonal
exchanges and re-indexings of ideal triangulations of `U`, and `θ` maps the square root fraction
algebra of the restriction of `T'`, embedded in that of `T'`, to the square root fraction
algebra of the restriction of `T`, by the coordinate change of Hiatt of that sequence.

The restrictions are taken in the sense of `Surface.IdealTriangulation.IsRestriction`, with
arbitrary index sets; the index sets of the faces and of the edges of the part may change along
the sequence, since a re-indexing may exchange the indices of two components of the surface.

## Main statements

* `Homeomorph.IsotopicB.exists_restrict_clopen`: a homeomorphism isotopic to the identity maps
  every open and closed set onto itself, and its restriction is isotopic to the identity.
* `Surface.IdealTriangulation.IsDiagonalExchange.faceSet_subset_iff`, `edgeSet_subset_iff`: a
  diagonal exchange keeps the faces and the edges that lie in an open and closed set.
* `Surface.IdealTriangulation.IsDiagonalExchange.restrict`: a diagonal exchange in a square of
  `U` restricts to a diagonal exchange.
* `Skein.IsHiattChange.exists_restrict`: the restriction of a coordinate change of Hiatt.
-/

open Set Topology

namespace Homeomorph

/-- A homeomorphism isotopic to the identity maps every open and closed set onto itself, and its
restriction to such a set is isotopic to the identity. -/
theorem IsotopicB.exists_restrict_clopen {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsClopen U) {h : X ≃ₜ X} (hh : (Homeomorph.refl X).IsotopicB h) :
    ∃ h₀ : U ≃ₜ U, (Homeomorph.refl U).IsotopicB h₀ ∧ ∀ x : U, (h₀ x : X) = h x := by
  obtain ⟨H, h0, h1, hH⟩ := isotopic_iff.1 hh
  have hpath : ∀ V : Set X, IsClopen V → ∀ x ∈ V, ∀ t : unitInterval, H (t, x) ∈ V := by
    intro V hV x hx t
    have hc : IsPreconnected (range fun s : unitInterval => H (s, x)) :=
      isPreconnected_range (H.continuous.comp (Continuous.prodMk_left x))
    have h0x : H (0, x) = x := h0 x
    exact hc.subset_isClopen hV ⟨x, ⟨0, h0x⟩, hx⟩ ⟨t, rfl⟩
  have hmem : ∀ (t : unitInterval) (x : X), x ∈ U ↔ H (t, x) ∈ U := fun t x =>
    ⟨fun hx => hpath U hU x hx t, fun hx => by
      by_contra hxU
      exact hpath Uᶜ hU.compl x hxU t hx⟩
  have hmem1 : ∀ x : X, x ∈ U ↔ h x ∈ U := fun x => by
    rw [← h1 x]
    exact hmem 1 x
  refine ⟨h.subtype hmem1, isotopic_iff.2 ⟨⟨fun p => ⟨H (p.1, p.2.1), (hmem p.1 p.2.1).1 p.2.2⟩,
    Continuous.subtype_mk (H.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _⟩,
    fun x => Subtype.ext (h0 x.1), fun x => Subtype.ext (h1 x.1), fun t => ?_⟩, fun x => rfl⟩
  exact (((hH t).homeomorph _).subtype (p := (· ∈ U)) (q := (· ∈ U)) (hmem t)).isHomeomorph

end Homeomorph

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- Two preconnected sets with a common point lie in the same open and closed sets. -/
theorem subset_isClopen_iff_of_inter_nonempty {A B U : Set S} (hA : IsPreconnected A)
    (hB : IsPreconnected B) (hAB : (A ∩ B).Nonempty) (hU : IsClopen U) : A ⊆ U ↔ B ⊆ U := by
  obtain ⟨x, hxA, hxB⟩ := hAB
  exact ⟨fun h => hB.subset_isClopen hU ⟨x, hxB, h hxA⟩,
    fun h => hA.subset_isClopen hU ⟨x, hxA, h hxB⟩⟩

/-- A restriction to an open and closed set labels a part of the sides of the faces, glued to
no other face. -/
theorem IsRestriction.isSubLabelling {F₀ E₀ : Type*} {T : IdealTriangulation S F E} {U : Set S}
    {T₀ : IdealTriangulation U F₀ E₀} {a : F₀ → F} {b : E₀ → E} (h : IsRestriction T U T₀ a b)
    (hU : IsClopen U) : IsSubLabelling T.side T₀.side a b :=
  ⟨h.face_injective, h.edge_injective, h.side_eq, fun _ hf k e₀ => h.side_ne_edge hU hf k e₀⟩

namespace IsDiagonalExchange

variable [DecidableEq F] {T T' : IdealTriangulation S F E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- The diagonal of a diagonal exchange is a side at two places only. -/
theorem side_eq_diag (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (hne : f₁ ≠ f₂) (f : F)
    (k : Fin 3) (hfk : T.side f k = T.side f₁ k₁) : (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂) := by
  rcases T.side_le_two (f, k) (f₁, k₁) (f₂, k₂) hfk h.2.1 with h1 | h1 | h1
  · exact Or.inl ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  · exact absurd (congrArg Prod.fst h1) hne
  · exact Or.inr ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩

/-- A diagonal exchange keeps the edges that lie in an open and closed set. -/
theorem edgeSet_subset_iff (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (hne : f₁ ≠ f₂)
    {U : Set S} (hU : IsClopen U) (e : E) : T'.edgeSet e ⊆ U ↔ T.edgeSet e ⊆ U := by
  by_cases he : e = T.side f₁ k₁
  · subst he
    obtain ⟨x, -, hx⟩ := (h.2.2.2.2.2 hne).2.1 1 one_pos
    rw [subset_isClopen_iff_of_inter_nonempty (T'.isConnected_edgeSet _).isPreconnected
      (T.isPreconnected_faceSet f₁) ⟨_, hx, ⟨x, rfl⟩⟩ hU, T.edgeSet_side_subset_iff hU]
  · rw [h.2.2.2.1 e he]

/-- A diagonal exchange keeps the faces that lie in an open and closed set. -/
theorem faceSet_subset_iff (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (hne : f₁ ≠ f₂)
    {U : Set S} (hU : IsClopen U) (f : F) : T'.faceSet f ⊆ U ↔ T.faceSet f ⊆ U := by
  have key : ∀ k k' : Fin 3, T'.side f k = T.side f k' → (T'.faceSet f ⊆ U ↔ T.faceSet f ⊆ U) :=
    fun k k' hk => by
      rw [← T'.edgeSet_side_subset_iff hU f k, h.edgeSet_subset_iff hne hU, hk,
        T.edgeSet_side_subset_iff hU]
  have hside := h.2.2.1
  by_cases h1 : f = f₁
  · subst h1
    exact key (k₁ + 1) (k₁ + 2) (by rw [hside, flipSide_fst_add_one _ _ _ _ _ hne])
  · by_cases h2 : f = f₂
    · subst h2
      exact key (k₂ + 1) (k₂ + 2) (by rw [hside, flipSide_snd_add_one _ _ _ _ _ hne])
    · exact key 0 0 (by rw [hside, flipSide_of_ne _ _ _ _ _ h1 h2])

variable {F₀ E₀ : Type*} {U : Set S} {T₀ T₁ : IdealTriangulation U F₀ E₀} {a : F₀ → F}
  {b : E₀ → E}

/-- After a diagonal exchange, the triangulation has a restriction to an open and closed set
along the same maps of faces and of edges as before. -/
theorem exists_isRestriction (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (hne : f₁ ≠ f₂)
    (hU : IsClopen U) (hr : IsRestriction T U T₀ a b) :
    ∃ T₁ : IdealTriangulation U F₀ E₀, IsRestriction T' U T₁ a b := by
  refine T'.exists_isRestriction_of_range hU hr.face_injective hr.edge_injective ?_ ?_
  · rw [hr.range_face]
    ext f
    exact (h.faceSet_subset_iff hne hU f).symm
  · rw [hr.range_edge hU]
    ext e
    exact (h.edgeSet_subset_iff hne hU e).symm

/-- A diagonal exchange in a square of two faces of an open and closed set restricts to a
diagonal exchange of the restrictions to that set. -/
theorem restrict [DecidableEq F₀] {g₁ g₂ : F₀}
    (h : T.IsDiagonalExchange T' (a g₁) k₁ (a g₂) k₂) (hne : a g₁ ≠ a g₂) (hU : IsClopen U)
    (hr : IsRestriction T U T₀ a b) (hr' : IsRestriction T' U T₁ a b) :
    T₀.IsDiagonalExchange T₁ g₁ k₁ g₂ k₂ := by
  have hg : g₁ ≠ g₂ := fun e => hne (congrArg a e)
  have hs : T₀.side g₁ k₁ = T₀.side g₂ k₂ :=
    hr.edge_injective (by rw [← hr.side_eq, ← hr.side_eq, h.2.1])
  have hdiag : b (T₀.side g₁ k₁) = T.side (a g₁) k₁ := (hr.side_eq g₁ k₁).symm
  refine ⟨fun e => hg (congrArg Prod.fst e), hs, ?_, ?_, fun e => absurd e hg, fun _ => ⟨?_, ?_, ?_⟩⟩
  · funext f k
    apply hr.edge_injective
    rw [← hr'.side_eq, h.2.2.1]
    exact ((hr.isSubLabelling hU).flipSide g₁ k₁ g₂ k₂).side_eq f k
  · intro e he
    ext s
    rw [hr'.mem_edgeSet_iff, hr.mem_edgeSet_iff, h.2.2.2.1 (b e) fun hbe =>
      he (hr.edge_injective (hbe.trans hdiag.symm))]
  · intro s hs'
    have h1 := (h.2.2.2.2.2 hne).1 (by
      rw [← hdiag]
      exact (hr'.mem_edgeSet_iff s _).1 hs')
    rcases h1 with h1 | h1
    · exact Or.inl ((hr.mem_faceSet_iff s g₁).2 h1)
    · exact Or.inr ((hr.mem_faceSet_iff s g₂).2 h1)
  · intro ε hε
    obtain ⟨x, hx, hmem⟩ := (h.2.2.2.2.2 hne).2.1 ε hε
    refine ⟨x, hx, (hr'.mem_edgeSet_iff _ _).2 ?_⟩
    rw [hr.faceMap_eq, hdiag]
    exact hmem
  · intro ε hε
    obtain ⟨x, hx, hmem⟩ := (h.2.2.2.2.2 hne).2.2 ε hε
    refine ⟨x, hx, (hr'.mem_edgeSet_iff _ _).2 ?_⟩
    rw [hr.faceMap_eq, hdiag]
    exact hmem

/-- A diagonal exchange in a square of two faces outside an open and closed set does not change
the restriction to that set: the sides and the edges of the restrictions before and after the
exchange are the same. -/
theorem restrict_of_notMem (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂)
    (hU : IsClopen U) (hr : IsRestriction T U T₀ a b) (hr' : IsRestriction T' U T₁ a b)
    (h₁ : f₁ ∉ range a) (h₂ : f₂ ∉ range a) :
    T₁.side = T₀.side ∧ ∀ e, T₁.edgeSet e = T₀.edgeSet e := by
  constructor
  · funext f k
    apply hr.edge_injective
    rw [← hr'.side_eq, h.2.2.1, ← hr.side_eq]
    exact flipSide_of_ne _ _ _ _ _ (fun e => h₁ ⟨f, e⟩) (fun e => h₂ ⟨f, e⟩) k
  · intro e
    ext s
    rw [hr'.mem_edgeSet_iff, hr.mem_edgeSet_iff, h.2.2.2.1 (b e) fun hbe =>
      hr.side_ne_edge hU h₁ k₁ e hbe.symm]

end IsDiagonalExchange

/-- An isotopy and a re-indexing of an ideal triangulation restrict to an open and closed set:
the restrictions of the two triangulations differ by an isotopy of that set and a re-indexing
of the faces and of the edges that lie in it. -/
theorem IsIsotopic.exists_restrict {F₀ E₀ : Type*} {T T' : IdealTriangulation S F E}
    {σ : E ≃ E} {τ : F ≃ F} {r : F → Fin 3} (hiso : T.IsIsotopic T' σ)
    (hside : ∀ f k, T'.side (τ f) (k + r f) = σ (T.side f k)) {U : Set S} (hU : IsClopen U)
    {T₀ T₀' : IdealTriangulation U F₀ E₀} {a a' : F₀ → F} {b b' : E₀ → E}
    (h : IsRestriction T U T₀ a b) (h' : IsRestriction T' U T₀' a' b') :
    ∃ (σ₀ : E₀ ≃ E₀) (τ₀ : F₀ ≃ F₀), T₀.IsIsotopic T₀' σ₀ ∧
      (∀ f k, T₀'.side (τ₀ f) (k + r (a f)) = σ₀ (T₀.side f k)) ∧ ∀ e, b' (σ₀ e) = σ (b e) := by
  obtain ⟨g, hg, hedge⟩ := hiso
  obtain ⟨g₀, hg₀, hgg₀⟩ := hg.exists_restrict_clopen hU
  have hgU : ∀ A : Set S, g '' A ⊆ U ↔ A ⊆ U := fun A => by
    constructor
    · intro hA x hx
      by_contra hxU
      obtain ⟨g₁, -, hgg₁⟩ := hg.exists_restrict_clopen hU.compl
      have h1 : g x ∈ Uᶜ := by
        rw [← hgg₁ ⟨x, hxU⟩]
        exact (g₁ _).2
      exact h1 (hA ⟨x, hx, rfl⟩)
    · rintro hA _ ⟨x, hx, rfl⟩
      rw [← hgg₀ ⟨x, hA hx⟩]
      exact (g₀ _).2
  have hσ : ∀ e, e ∈ range b ↔ σ e ∈ range b' := fun e => by
    rw [h.range_edge hU, h'.range_edge hU, mem_ofPred_eq, mem_ofPred_eq, ← hedge, hgU]
  have hτ : ∀ f, f ∈ range a ↔ τ f ∈ range a' := fun f => by
    rw [h.range_face, h'.range_face, mem_ofPred_eq, mem_ofPred_eq,
      ← T.edgeSet_side_subset_iff hU f 0, ← T'.edgeSet_side_subset_iff hU (τ f) (0 + r f),
      hside, ← hedge, hgU]
  let σ₀ : E₀ ≃ E₀ := (Equiv.ofInjective b h.edge_injective).trans
    ((σ.subtypeEquiv hσ).trans (Equiv.ofInjective b' h'.edge_injective).symm)
  let τ₀ : F₀ ≃ F₀ := (Equiv.ofInjective a h.face_injective).trans
    ((τ.subtypeEquiv hτ).trans (Equiv.ofInjective a' h'.face_injective).symm)
  have hσ₀ : ∀ e, b' (σ₀ e) = σ (b e) := fun e =>
    Equiv.apply_ofInjective_symm h'.edge_injective _
  have hτ₀ : ∀ f, a' (τ₀ f) = τ (a f) := fun f =>
    Equiv.apply_ofInjective_symm h'.face_injective _
  refine ⟨σ₀, τ₀, ⟨g₀, hg₀, fun e => ?_⟩, fun f k => h'.edge_injective ?_, hσ₀⟩
  · ext x
    rw [h'.mem_edgeSet_iff, hσ₀, ← hedge]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, (h.mem_edgeSet_iff y e).1 hy, (hgg₀ y).symm⟩
    · rintro ⟨y, hy, hyx⟩
      refine ⟨⟨y, h.edgeSet_subset e hy⟩, (h.mem_edgeSet_iff _ e).2 hy, Subtype.ext ?_⟩
      rw [hgg₀]
      exact hyx
  · rw [← h'.side_eq, hτ₀, hside, hσ₀, h.side_eq]

end IdealTriangulation

end Surface

namespace Skein

open ChekhovFock QuantumTorus Surface Surface.IdealTriangulation

namespace ChekhovFock

variable {F E : Type*} [Fintype F] [DecidableEq F] [DecidableEq E] [Finite E] {R : Type*}
  [CommRing R] [IsDomain R] (ω : Rˣ)

/-- A diagonal exchange of a labelling, in a square of two faces whose diagonal is a side at two
places only, has a coordinate change of Hiatt. -/
theorem exists_isHiattFlip {side side' : F → Fin 3 → E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}
    (hf : f₁ ≠ f₂) (h₁₂ : side f₁ k₁ = side f₂ k₂)
    (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂))
    (hside : side' = flipSide side f₁ k₁ f₂ k₂) :
    ∃ θ : balancedFraction ω side' ≃ₐ[R] balancedFraction ω side,
      IsHiattFlip ω side side' f₁ k₁ f₂ k₂ θ := by
  subst hside
  refine ⟨hiattFlipEquiv ω side f₁ k₁ f₂ k₂ hf h₁₂ hi, hf, h₁₂, rfl, fun k hk x hx => ?_⟩
  rw [coe_hiattFlipEquiv_monomial ω side f₁ k₁ f₂ k₂ hf h₁₂ hi k hk x hx, flipFactor,
    ← dilogRatio_eq_prod]

end ChekhovFock

namespace IsHiattChange

variable {S : Type*} [TopologicalSpace S] {F E F₀ E₀ : Type*} [Fintype F] [DecidableEq F]
  [DecidableEq E] [Fintype F₀] [DecidableEq F₀] [DecidableEq E₀] [Finite E] [Finite E₀]
  {R : Type*} [CommRing R] [IsDomain R] {ω : Rˣ} {T T' : IdealTriangulation S F E} {U : Set S}
  {T₀ T₀' : IdealTriangulation U F₀ E₀} {a a' : F₀ → F} {b b' : E₀ → E}

omit [DecidableEq F] [DecidableEq E] in
/-- The coordinate change of an isotopy and a re-indexing restricts to an open and closed set:
it maps the square root fraction algebra of a restriction of the second triangulation to that
of a restriction of the first one, by a coordinate change of Hiatt. -/
theorem exists_restrict_of_isIsotopic {σ : E ≃ E} {τ : F ≃ F} {r : F → Fin 3}
    (hiso : T.IsIsotopic T' σ) (hside : ∀ f k, T'.side (τ f) (k + r f) = σ (T.side f k))
    {θ : balancedFraction ω T'.side ≃ₐ[R] balancedFraction ω T.side}
    (hθ : ∀ k ∈ balancedExponents T'.side, ∀ x : balancedFraction ω T'.side,
      (x : FractionField R ω (edgeForm T'.side)) =
          toFractionField ω (edgeForm T'.side) (monomial ω T'.side k) →
        (θ x : FractionField R ω (edgeForm T.side)) =
          toFractionField ω (edgeForm T.side) (monomial ω T.side (k ∘ σ)))
    (hU : IsClopen U) (h : IsRestriction T U T₀ a b) (h' : IsRestriction T' U T₀' a' b') :
    ∃ θ₀ : balancedFraction ω T₀'.side ≃ₐ[R] balancedFraction ω T₀.side,
      IsHiattChange ω T₀ T₀' θ₀ ∧
        θ.toAlgHom.comp (subLabellingHom ω (h'.isSubLabelling hU)) =
          (subLabellingHom ω (h.isSubLabelling hU)).comp θ₀.toAlgHom := by
  obtain ⟨σ₀, τ₀, hiso₀, hside₀, hσ₀⟩ := hiso.exists_restrict hside hU h h'
  refine ⟨reindexEquiv T₀.side T₀'.side σ₀ τ₀ (fun f => r (a f)) hside₀ ω,
    IsHiattChange.reindex T₀ T₀' σ₀ τ₀ _ _ hiso₀ hside₀
      (coe_reindexEquiv T₀.side T₀'.side σ₀ τ₀ _ hside₀ ω), ?_⟩
  refine algHom_ext_balancedFraction ω T₀'.side fun k hk x hx => Subtype.ext ?_
  have h1 := hθ (extendExponent b' k)
    (((h'.isSubLabelling hU).extendExponent_mem_balancedExponents_iff k).2 hk)
    (subLabellingHom ω (h'.isSubLabelling hU) x) (coe_subLabellingHom_monomial ω _ k hk x hx)
  have h2 := coe_reindexEquiv T₀.side T₀'.side σ₀ τ₀ _ hside₀ ω k hk x hx
  have hk₀ : k ∘ σ₀ ∈ balancedExponents T₀.side :=
    (reindexExponentEquiv T₀.side T₀'.side σ₀ τ₀ _ hside₀ ⟨k, hk⟩).2
  have h3 : extendExponent b' k ∘ σ = extendExponent b (k ∘ σ₀) := by
    funext e
    by_cases he : e ∈ range b
    · obtain ⟨e₀, rfl⟩ := he
      rw [Function.comp_apply, ← hσ₀, extendExponent_apply h'.edge_injective,
        extendExponent_apply h.edge_injective, Function.comp_apply]
    · rw [Function.comp_apply, extendExponent_apply_of_notMem _ he,
        extendExponent_apply_of_notMem]
      rintro ⟨e₁, he₁⟩
      apply he
      refine ⟨σ₀.symm e₁, σ.injective ?_⟩
      rw [← hσ₀, Equiv.apply_symm_apply, he₁]
  change (θ (subLabellingHom ω (h'.isSubLabelling hU) x) : FractionField R ω (edgeForm T.side)) =
    (subLabellingHom ω (h.isSubLabelling hU)
      (reindexEquiv T₀.side T₀'.side σ₀ τ₀ (fun f => r (a f)) hside₀ ω x) :
      FractionField R ω (edgeForm T.side))
  rw [h1, coe_subLabellingHom_monomial ω _ (k ∘ σ₀) hk₀ _ h2, h3]

/-- The coordinate change of a diagonal exchange restricts to an open and closed set: it maps
the square root fraction algebra of a restriction of the second triangulation to that of a
restriction of the first one, by a coordinate change of Hiatt. -/
theorem exists_restrict_of_isDiagonalExchange {f₁ f₂ : F} {k₁ k₂ : Fin 3}
    (hex : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂)
    {θ : balancedFraction ω T'.side ≃ₐ[R] balancedFraction ω T.side}
    (hθ : IsHiattFlip ω T.side T'.side f₁ k₁ f₂ k₂ θ) (hU : IsClopen U)
    (h : IsRestriction T U T₀ a b) (h' : IsRestriction T' U T₀' a' b') :
    ∃ θ₀ : balancedFraction ω T₀'.side ≃ₐ[R] balancedFraction ω T₀.side,
      IsHiattChange ω T₀ T₀' θ₀ ∧
        θ.toAlgHom.comp (subLabellingHom ω (h'.isSubLabelling hU)) =
          (subLabellingHom ω (h.isSubLabelling hU)).comp θ₀.toAlgHom := by
  have hne := hθ.1
  obtain ⟨T₁, h₁⟩ := hex.exists_isRestriction hne hU h
  -- the restriction of `T'` along the maps of `T` differs from the given one by a re-indexing
  obtain ⟨θ₂, hθ₂, hc₂⟩ := exists_restrict_of_isIsotopic (ω := ω) (T := T') (T' := T')
    (σ := Equiv.refl E) (τ := Equiv.refl F) (r := fun _ => 0)
    ⟨Homeomorph.refl S, Homeomorph.IsotopicB.refl _, fun e => by simp⟩ (fun f k => by simp)
    (θ := AlgEquiv.refl) (fun k hk x hx => hx) hU h₁ h'
  have hc₂' : subLabellingHom ω (h'.isSubLabelling hU) =
      (subLabellingHom ω (h₁.isSubLabelling hU)).comp θ₂.toAlgHom := hc₂
  by_cases hf₁ : f₁ ∈ range a
  · have hf₂ : f₂ ∈ range a := by
      rw [h.range_face] at hf₁ ⊢
      rw [mem_ofPred_eq] at hf₁ ⊢
      rwa [← T.edgeSet_side_subset_iff hU f₂ k₂, ← hex.2.1, T.edgeSet_side_subset_iff hU]
    obtain ⟨g₁, rfl⟩ := hf₁
    obtain ⟨g₂, rfl⟩ := hf₂
    have hg : g₁ ≠ g₂ := fun e => hne (congrArg a e)
    have hex₀ := hex.restrict hne hU h h₁
    obtain ⟨θ₁, hθ₁⟩ := exists_isHiattFlip (R := R) ω hg hex₀.2.1
      (fun f k hfk => hex₀.side_eq_diag hg f k hfk) hex₀.2.2.1
    refine ⟨θ₂.trans θ₁, IsHiattChange.trans T₀ T₁ T₀' θ₁ θ₂
      (IsHiattChange.exchange T₀ T₁ g₁ k₁ g₂ k₂ θ₁ hex₀ hθ₁) hθ₂, ?_⟩
    have hc₁ := IsHiattFlip.comp_subLabellingHom ω (h.isSubLabelling hU) (h₁.isSubLabelling hU)
      hθ hθ₁
    rw [hc₂', ← AlgHom.comp_assoc, hc₁, AlgHom.comp_assoc]
    exact congrArg _ (AlgHom.ext fun _ => rfl)
  · have hf₂ : f₂ ∉ range a := by
      rw [h.range_face] at hf₁ ⊢
      rw [mem_ofPred_eq] at hf₁ ⊢
      rwa [← T.edgeSet_side_subset_iff hU f₂ k₂, ← hex.2.1, T.edgeSet_side_subset_iff hU]
    obtain ⟨hs, he⟩ := hex.restrict_of_notMem hU h h₁ hf₁ hf₂
    have hside₁ : ∀ f k, T₁.side (Equiv.refl F₀ f) (k + (fun _ => 0 : F₀ → Fin 3) f) =
        Equiv.refl E₀ (T₀.side f k) := fun f k => by simp [hs]
    refine ⟨θ₂.trans (reindexEquiv T₀.side T₁.side (Equiv.refl E₀) (Equiv.refl F₀) (fun _ => 0)
      hside₁ ω), IsHiattChange.trans T₀ T₁ T₀' _ θ₂
      (IsHiattChange.reindex T₀ T₁ (Equiv.refl E₀) (Equiv.refl F₀) (fun _ => 0) _
        ⟨Homeomorph.refl U, Homeomorph.IsotopicB.refl _, fun e => by simp [he]⟩ hside₁
        (coe_reindexEquiv T₀.side T₁.side _ _ _ hside₁ ω)) hθ₂, ?_⟩
    have hc₁ : θ.toAlgHom.comp (subLabellingHom ω (h₁.isSubLabelling hU)) =
        (subLabellingHom ω (h.isSubLabelling hU)).comp
          (reindexEquiv T₀.side T₁.side (Equiv.refl E₀) (Equiv.refl F₀) (fun _ => 0)
            hside₁ ω).toAlgHom := by
      refine algHom_ext_balancedFraction ω T₁.side fun k hk x hx => Subtype.ext ?_
      have h2 := coe_reindexEquiv T₀.side T₁.side _ _ _ hside₁ ω k hk x hx
      have hk₀ : k ∈ balancedExponents T₀.side := hs ▸ hk
      change (θ (subLabellingHom ω (h₁.isSubLabelling hU) x) :
          FractionField R ω (edgeForm T.side)) =
        (subLabellingHom ω (h.isSubLabelling hU) (reindexEquiv T₀.side T₁.side (Equiv.refl E₀)
          (Equiv.refl F₀) (fun _ => 0) hside₁ ω x) : FractionField R ω (edgeForm T.side))
      rw [IsHiattFlip.coe_apply_subLabellingHom_of_notMem ω (h.isSubLabelling hU)
        (h₁.isSubLabelling hU) hf₁ hf₂ hθ k hk x hx,
        coe_subLabellingHom_monomial ω _ k hk₀ _ h2]
    rw [hc₂', ← AlgHom.comp_assoc, hc₁, AlgHom.comp_assoc]
    exact congrArg _ (AlgHom.ext fun _ => rfl)

/-- **Restriction of a coordinate change of Hiatt.**  Let `θ` be a coordinate change of Hiatt
from an ideal triangulation `T'` to an ideal triangulation `T` of a surface, and let `T₀`,
`T₀'` be restrictions of `T`, `T'` to an open and closed set, with the same index sets.  Then
`θ` maps the square root fraction algebra of `T₀'`, embedded in that of `T'`, to that of `T₀`,
by a coordinate change of Hiatt from `T₀'` to `T₀`. -/
theorem exists_restrict {θ : balancedFraction ω T'.side ≃ₐ[R] balancedFraction ω T.side}
    (hθ : IsHiattChange ω T T' θ) (hU : IsClopen U) (h : IsRestriction T U T₀ a b)
    (h' : IsRestriction T' U T₀' a' b') :
    ∃ θ₀ : balancedFraction ω T₀'.side ≃ₐ[R] balancedFraction ω T₀.side,
      IsHiattChange ω T₀ T₀' θ₀ ∧
        θ.toAlgHom.comp (subLabellingHom ω (h'.isSubLabelling hU)) =
          (subLabellingHom ω (h.isSubLabelling hU)).comp θ₀.toAlgHom := by
  induction hθ generalizing T₀ T₀' a a' b b' with
  | exchange T T' f₁ k₁ f₂ k₂ θ hex hflip =>
    exact exists_restrict_of_isDiagonalExchange hex hflip hU h h'
  | reindex T T' σ τ r θ hiso hside hθ =>
    exact exists_restrict_of_isIsotopic hiso hside hθ hU h h'
  | trans T T' T'' θ θ' _ _ ih ih' =>
    obtain ⟨T₁, a₁, b₁, h₁⟩ := h.exists_isRestriction hU T'
    obtain ⟨θ₀, hθ₀, hc⟩ := ih h h₁
    obtain ⟨θ₀', hθ₀', hc'⟩ := ih' h₁ h'
    refine ⟨θ₀'.trans θ₀, IsHiattChange.trans T₀ T₁ T₀' θ₀ θ₀' hθ₀ hθ₀', ?_⟩
    have h1 : (θ'.trans θ).toAlgHom = θ.toAlgHom.comp θ'.toAlgHom := rfl
    have h2 : (θ₀'.trans θ₀).toAlgHom = θ₀.toAlgHom.comp θ₀'.toAlgHom := rfl
    rw [h1, h2, AlgHom.comp_assoc, hc', ← AlgHom.comp_assoc, hc, AlgHom.comp_assoc]

end IsHiattChange

end Skein
