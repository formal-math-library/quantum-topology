/-
Comparisons on connected surfaces of bounded rank extend to all surfaces of bounded rank.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.ComponentExtension
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.GlueingSplit
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.GlueingTransport
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.GlueingUnion
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereHom

/-!
# Comparisons by components

The surfaces of bounded rank are given component by component, so bijective natural maps on the
connected ones extend, uniquely, to bijective, natural and multiplicative maps on all of them.
The extended maps commute with every glueing if they do with those with connected glued surface,
as every glueing is one beside an untouched surface.

## Main results

* `FarTopology.ConformalBlocks.Comparison.isComponentwise_hasRankLE`: the rank is componentwise.
* `FarTopology.ConformalBlocks.Comparison.eq_glueTransport_of_connected`: glueings with connected
  glued surface decide.
* `FarTopology.ConformalBlocks.Comparison.exists_isComparisonOn_of_connected`: the extension.
* `FarTopology.ConformalBlocks.Comparison.eq_of_eq_on_connected_of_hasRankLE`: its uniqueness.
-/

noncomputable section

open CategoryTheory AlgebraicTopology BordismB BordismB.MarkedSurface Function
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks.Comparison

/-- A summand of a union has at most the rank of the union. -/
theorem hasRankLE_of_union {k : ℕ} {S T : MarkedSurface} (h : HasRankLE k (S.union T)) :
    HasRankLE k S ∧ HasRankLE k T := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · have := finite_singularCohomologyB_one_of_compactSpace (𝓡 2)
      (S.surface.sum T.surface).carrier
    have hle : ∀ a ∈ (S.surface.sum T.surface).componentClasses (Sum.inl x),
        restrictFst S.surface T.surface a ∈ S.surface.componentClasses x := fun a ha => by
      rw [componentClasses_inl] at ha
      exact ha.1
    refine (LinearMap.finrank_le_finrank_of_surjective
      (f := (restrictFst S.surface T.surface).restrict hle) fun b => ?_).trans (h (Sum.inl x))
    obtain ⟨a, ha₁, ha₂⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq
      (X := S.surface.carrier) (Y := T.surface.carrier) ℤ ℤ 1 b.1 0
    have ha : a ∈ (S.surface.sum T.surface).componentClasses (Sum.inl x) := by
      rw [componentClasses_inl]
      exact ⟨(congrArg (· ∈ S.surface.componentClasses x) ha₁).mpr b.2, ha₂⟩
    exact ⟨⟨a, ha⟩, Subtype.ext ha₁⟩
  · have := finite_singularCohomologyB_one_of_compactSpace (𝓡 2)
      (S.surface.sum T.surface).carrier
    have hle : ∀ a ∈ (S.surface.sum T.surface).componentClasses (Sum.inr y),
        restrictSnd S.surface T.surface a ∈ T.surface.componentClasses y := fun a ha => by
      rw [componentClasses_inr] at ha
      exact ha.1
    refine (LinearMap.finrank_le_finrank_of_surjective
      (f := (restrictSnd S.surface T.surface).restrict hle) fun b => ?_).trans (h (Sum.inr y))
    obtain ⟨a, ha₁, ha₂⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq
      (X := S.surface.carrier) (Y := T.surface.carrier) ℤ ℤ 1 0 b.1
    have ha : a ∈ (S.surface.sum T.surface).componentClasses (Sum.inr y) := by
      rw [componentClasses_inr]
      exact ⟨(congrArg (· ∈ T.surface.componentClasses y) ha₂).mpr b.2, ha₁⟩
    exact ⟨⟨a, ha⟩, Subtype.ext ha₂⟩

/-- **A rank bound is given component by component.** -/
theorem isComponentwise_hasRankLE (k : ℕ) : IsComponentwise (HasRankLE k) where
  of_diffeo f h := h.of_markedDiffeo f
  union_iff := ⟨hasRankLE_of_union, fun h => h.1.union h.2⟩
  of_isEmpty h x := (h.false x).elim
  sphere _ := Module.finrank_zero_of_subsingleton.trans_le (Nat.zero_le _)

variable {Λ : Type} [LabelSet Λ] [Finite Λ] {V W : BordismB.ModularFunctor Λ}

/-- **Glueings with connected glued surface decide**: natural and multiplicative maps which
commute with them commute with all glueings. -/
theorem eq_glueTransport_of_connected {j k : ℕ} {J : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A}
    (hn : ∀ (A B : Labeled Λ) (f : A ⟶ B), HasRankLE k A.toMarkedSurface →
      ∀ x, J B (V.map f x) = W.map f (J A x))
    (hu : ∀ A B : Labeled Λ, HasRankLE k A.toMarkedSurface → HasRankLE k B.toMarkedSurface → ∀ x,
      W.unionIso A B (J (A.sum B) x) = TensorProduct.map (J A) (J B) (V.unionIso A B x))
    (hc : ∀ {S S' : MarkedSurface} {p q : S.points}
      {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
      (G : S.Glueing p q c S') (l : S'.points → Λ), ConnectedSpace S'.surface.carrier →
      HasRankLE j S → HasRankLE k S' → J (Labeled.mk S' l) = glueTransport V W J G l)
    {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (l : S'.points → Λ) (hS : HasRankLE j S) (hS' : HasRankLE k S') :
    J (Labeled.mk S' l) = glueTransport V W J G l := by
  obtain ⟨S₀, A, T, p₀, q₀, c₀, G₀, φ, φ', hA, hp, hq, hcol⟩ := exists_split_of_glueing G
  obtain ⟨c', G', hG'⟩ := exists_glueing_union G₀ T
  have hAT : HasRankLE k (A.union T) := (hasRankLE_iff φ' k).2 hS'
  have hST : HasRankLE k (S₀.union T) := (hasRankLE_iff φ k).2 (hasRankLE_of_glueing G hS')
  obtain ⟨hS₀, hT⟩ := hasRankLE_of_union hST
  have hS₀j : HasRankLE j S₀ := (hasRankLE_of_union ((hasRankLE_iff φ j).2 hS)).1
  let lA : A.points → Λ := fun a =>
    l ⟨φ'.1 (Sum.inl a.1), (φ'.2.apply_mem_points_iff _).2 (A.sumInl T a).2⟩
  let lT : T.points → Λ := fun b =>
    l ⟨φ'.1 (Sum.inr b.1), (φ'.2.apply_mem_points_iff _).2 (A.sumInr T b).2⟩
  let g : (Labeled.mk A lA).sum (Labeled.mk T lT) ⟶ Labeled.mk S' l :=
    ⟨⟨Quot.mk _ φ', 0⟩, Morphism.preservesLabels_of_mk φ' rfl (by rintro ⟨a | b, h⟩ <;> rfl)⟩
  have hglued : G'.IsGluedMorphism G ⟨Quot.mk _ φ, 0⟩ g.toMorphism :=
    ⟨rfl, φ, φ', rfl, rfl, hp, hq, fun y _ => (hcol y).trans (congrArg φ.1 (hG' y).symm)⟩
  have hkey : J ((Labeled.mk A lA).sum (Labeled.mk T lT)) =
      glueTransport V W J G' ((Labeled.mk A lA).sum (Labeled.mk T lT)).label := by
    refine LinearMap.ext fun y => (W.unionIso (Labeled.mk A lA) (Labeled.mk T lT)).injective ?_
    refine (hu (Labeled.mk A lA) (Labeled.mk T lT) (hasRankLE_of_union hAT).1 hT y).trans
      (Eq.trans ?_ (unionIso_glueTransport hG' (fun m m₂ f => hn _ _ f hST) lA lT
        (fun μ => hu _ _ hS₀ hT) y).symm)
    rw [hc G₀ lA hA hS₀j (hasRankLE_of_union hAT).1]
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (bijective_map V g).surjective x
  have h : glueTransport V W J G l (V.map g y) =
      W.map g (glueTransport V W J G' ((Labeled.mk A lA).sum (Labeled.mk T lT)).label y) :=
    glueTransport_natural J G' G g _ hglued (fun m m₂ f => hn _ _ f hST) y
  exact (hn _ _ g hAT y).trans ((congrArg _ (LinearMap.congr_fun hkey y)).trans h.symm)

/-- **The extension to all surfaces of bounded rank**: bijective natural maps on the connected
surfaces of bounded rank extend to bijective, natural and multiplicative ones on all, and these
commute with the glueings when they do with those with connected glued surface. -/
theorem exists_isComparisonOn_of_connected (hV : HasSymmetricUnion V) (hW : HasSymmetricUnion W)
    (k : ℕ) (I : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A)
    (hb : ∀ A : Labeled Λ, ConnectedSpace A.toMarkedSurface.surface.carrier →
      HasRankLE k A.toMarkedSurface → Bijective (I A))
    (hn : ∀ (A B : Labeled Λ) (f : A ⟶ B), ConnectedSpace A.toMarkedSurface.surface.carrier →
      HasRankLE k A.toMarkedSurface → ∀ x, I B (V.map f x) = W.map f (I A x)) :
    ∃ J : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A,
      (∀ A : Labeled Λ, ConnectedSpace A.toMarkedSurface.surface.carrier →
        HasRankLE k A.toMarkedSurface → J A = I A) ∧
      (∀ A B : Labeled Λ, HasRankLE k A.toMarkedSurface → HasRankLE k B.toMarkedSurface → ∀ x,
        W.unionIso A B (J (A.sum B) x) = TensorProduct.map (J A) (J B) (V.unionIso A B x)) ∧
      (∀ A : Labeled Λ, HasRankLE k A.toMarkedSurface → Bijective (J A)) ∧
      (∀ (A B : Labeled Λ) (f : A ⟶ B), HasRankLE k A.toMarkedSurface →
        ∀ x, J B (V.map f x) = W.map f (J A x)) ∧
      ∀ j : ℕ, (∀ {S S' : MarkedSurface} {p q : S.points}
          {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
            Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
          (G : S.Glueing p q c S') (l : S'.points → Λ), ConnectedSpace S'.surface.carrier →
          HasRankLE j S → HasRankLE k S' → J (Labeled.mk S' l) = glueTransport V W J G l) →
        ∀ {S S' : MarkedSurface} {p q : S.points}
          {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
            Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
          (G : S.Glueing p q c S') (l : S'.points → Λ),
          HasRankLE j S → HasRankLE k S' → J (Labeled.mk S' l) = glueTransport V W J G l := by
  have hP := isComponentwise_hasRankLE k
  have hnat : ∀ (A B : Labeled Λ) (f : A ⟶ B), HasRankLE k A.toMarkedSurface →
      Intertwines f (extension V W I A) (extension V W I B) :=
    fun A B f hA => extension_natural hP I hb hn hV hW f hA
  have hmul : ∀ A B : Labeled Λ, HasRankLE k A.toMarkedSurface → HasRankLE k B.toMarkedSurface →
      ∀ x, W.unionIso A B (extension V W I (A.sum B) x) =
        TensorProduct.map (extension V W I A) (extension V W I B) (V.unionIso A B x) :=
    fun A B hA hB x => by
      rw [extension_union hP I hb hn hV hW hA hB]
      exact unionIso_unionMap _ _ x
  exact ⟨extension V W I, fun A hc hA => extension_eq_of_connected hP I hn hc hA, hmul,
    fun A hA => bijective_extension hP I hb hA, hnat,
    fun j hc {S S'} {p q} {c} G l => eq_glueTransport_of_connected hnat hmul hc G l⟩

/-- **Uniqueness**: bijective, natural and multiplicative maps on the surfaces of bounded rank
are determined by the connected surfaces. -/
theorem eq_of_eq_on_connected_of_hasRankLE (k : ℕ)
    (I J : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A)
    (hIb : ∀ A : Labeled Λ, HasRankLE k A.toMarkedSurface → Bijective (I A))
    (hJb : ∀ A : Labeled Λ, HasRankLE k A.toMarkedSurface → Bijective (J A))
    (hIn : ∀ (A B : Labeled Λ) (f : A ⟶ B), HasRankLE k A.toMarkedSurface →
      HasRankLE k B.toMarkedSurface → ∀ x, I B (V.map f x) = W.map f (I A x))
    (hJn : ∀ (A B : Labeled Λ) (f : A ⟶ B), HasRankLE k A.toMarkedSurface →
      HasRankLE k B.toMarkedSurface → ∀ x, J B (V.map f x) = W.map f (J A x))
    (hIu : ∀ A B : Labeled Λ, HasRankLE k A.toMarkedSurface → HasRankLE k B.toMarkedSurface → ∀ x,
      W.unionIso A B (I (A.sum B) x) = TensorProduct.map (I A) (I B) (V.unionIso A B x))
    (hJu : ∀ A B : Labeled Λ, HasRankLE k A.toMarkedSurface → HasRankLE k B.toMarkedSurface → ∀ x,
      W.unionIso A B (J (A.sum B) x) = TensorProduct.map (J A) (J B) (V.unionIso A B x))
    (heq : ∀ A : Labeled Λ, ConnectedSpace A.toMarkedSurface.surface.carrier →
      HasRankLE k A.toMarkedSurface → I A = J A)
    (A : Labeled Λ) (hA : HasRankLE k A.toMarkedSurface) : I A = J A :=
  eq_of_eq_on_connected (isComponentwise_hasRankLE k) hIb hJb hIn hJn
    (fun A B hA hB => LinearMap.ext fun x => (W.unionIso A B).injective
      ((hIu A B hA hB x).trans (unionIso_unionMap _ _ x).symm))
    (fun A B hA hB => LinearMap.ext fun x => (W.unionIso A B).injective
      ((hJu A B hA hB x).trans (unionIso_unionMap _ _ x).symm))
    heq hA

end FarTopology.ConformalBlocks.Comparison
