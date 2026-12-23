/-
The simplices of the space of bordisms with framed functions.
-/
import Canon.Lemmas.Published5.HeightFunction
import Canon.Published5.BordFF

/-!
# The stages of the space of bordisms with framed functions

The space of bordisms with framed functions is the colimit of the spaces of bordisms in
`ℝ^r × ℝ^(n+1)` with framed functions.  Its simplices come from these stages.

## Main results

* `Published5.exists_framedBordSimplex_iff`: the families of bordisms whose height is a framed
  function.
* `Published5.FramedBord.exists_ι`, `Published5.FramedBord.exists_ι₂`: every simplex comes from a
  stage, and two simplices come from a common stage.
* `Published5.FramedBord.ι_injective`: the stages are contained in the colimit.
* `Published5.FramedBord.ι_ofSubset`, `Published5.FramedBord.ι_forget`: the structure maps on the
  stages.
-/

open Set Manifold CategoryTheory Limits Opposite
open scoped Manifold ContDiff

noncomputable section

namespace Published5

open HigherBord HigherTangle

variable {r m d l : ℕ} {K : Set (FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m)))}
  {k : Fin (d + 1) → ℕ}

/-- The family `σ` of bordisms has a smooth family of framed functions of the class `K` with the
heights as functions if and only if these heights have compatible framings of the class `K`. -/
theorem exists_framedBordSimplex_iff {σ : PBordSimplex r m (d + 1) k l} :
    (∃ τ : FramedBordSimplex r m d K k l, τ.toPBordSimplex = σ ∧
      ∀ s b, (τ.framedFunction s).toFun b = height b.1) ↔
    ∃ F : ∀ s, FramedFunctionOn m (fibre σ.M s), (∀ s b, (F s).toFun b = height b.1) ∧
      HasCompatibleFrames F ∧ ∀ s, (F s).IsOfClass K := by
  constructor
  · rintro ⟨τ, rfl, h⟩
    exact ⟨fun s => (τ.framedFunction s).toFramedFunctionOn, h, τ.isFramedFamily.2, τ.isOfClass⟩
  · rintro ⟨F, h, hF, hK⟩
    exact ⟨⟨σ, fun s => .ofHeight (F s) (h s), fun s => isCut_of_eq_height (h s),
      isFramedFamily_ofHeight_iff.2 hF, hK⟩, rfl, h⟩

namespace FramedBordSimplex

/-- Two simplices are equal if and only if the underlying families of bordisms, the functions and
the framing vectors are. -/
theorem ext_frame_iff {σ τ : FramedBordSimplex r m d K k l} :
    σ = τ ↔ σ.toPBordSimplex = τ.toPBordSimplex ∧
      (∀ s b hb hb', (σ.framedFunction s).toFun ⟨b, hb⟩ = (τ.framedFunction s).toFun ⟨b, hb'⟩) ∧
      ∀ s b hb hb' i,
        (σ.framedFunction s).frame ⟨b, hb⟩ i = (τ.framedFunction s).frame ⟨b, hb'⟩ i :=
  ⟨by rintro rfl; exact ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩,
    fun h => ext_frame h.1 h.2.1 h.2.2⟩

/-- A family of bordisms is determined by its intervals and the set that it is in `ℝ^∞`. -/
theorem toPBordSimplex_eq_of_toInf {σ τ : PBordSimplex r m (d + 1) k l} (hI : σ.I = τ.I)
    (hM : Total.toInf '' σ.M = Total.toInf '' τ.M) : σ = τ :=
  PBordSimplex.ext hI (Total.toInf_injective.image_injective hM)

/-- Adding a coordinate loses nothing. -/
theorem stabilize_injective :
    Function.Injective (stabilize : FramedBordSimplex r m d K k l → _) := fun σ τ h => by
  obtain ⟨h1, h2, h3⟩ := ext_frame_iff.1 h
  have h4 : ∀ (ρ : FramedBordSimplex r m d K k l) {s} {b}, b ∈ fibre ρ.1.M s →
      inclLast r (d + 1) b ∈ fibre ρ.stabilize.1.M s := fun ρ s b hb =>
    (⟨by rwa [dropLast_inclLast], inclLast_last b⟩ :
      inclLast r (d + 1) b ∈ addCoordinate (fibre ρ.1.M s))
  have h5 : ∀ (ρ : FramedBordSimplex r m d K k l) s b (hb : b ∈ fibre ρ.1.M s),
      (ρ.stabilize.framedFunction s).toFun ⟨_, h4 ρ hb⟩ = (ρ.framedFunction s).toFun ⟨b, hb⟩ ∧
      ∀ i, (ρ.stabilize.framedFunction s).frame ⟨_, h4 ρ hb⟩ i =
        inclLast r (d + 1) ((ρ.framedFunction s).frame ⟨b, hb⟩ i) := fun ρ s b hb => by
    have h6 : (⟨dropLast r (d + 1) (inclLast r (d + 1) b), (h4 ρ hb).1⟩ : fibre ρ.1.M s) =
      ⟨b, hb⟩ := Subtype.ext (dropLast_inclLast b)
    exact ⟨congrArg _ h6, fun i => congrArg (fun b => inclLast r (d + 1)
      ((ρ.framedFunction s).frame b i)) h6⟩
  refine ext_frame (toPBordSimplex_eq_of_toInf (congrArg (·.I) h1) ?_)
    (fun s b hb hb' => ?_) fun s b hb hb' i => (inclLast r (d + 1)).injective ?_
  · rw [← σ.toPBordSimplex.toInf_image_stabilize, ← τ.toPBordSimplex.toInf_image_stabilize]
    exact congrArg (fun ρ => Total.toInf '' ρ.M) h1
  · rw [← (h5 σ s b hb).1, ← (h5 τ s b hb').1]
    exact h2 _ _ _ _
  · rw [← (h5 σ s b hb).2, ← (h5 τ s b hb').2]
    exact h3 _ _ _ _ _

end FramedBordSimplex

namespace FramedBord

variable {n : ℕ} (K : Set (FramedFunction (𝓡 (n + 1)) (EuclideanSpace ℝ (Fin (n + 1))))) (r : ℕ)
  {X : (Fin (n + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The inclusion of the bordisms in `ℝ^r × ℝ^(n+1)`. -/
def ι : FramedBordV r (n + 1) n K ⟶ FramedBord n K :=
  colimit.ι (Functor.ofSequence (X := fun r => FramedBordV r (n + 1) n K) fun r =>
    FramedBordV.stabilisation r (n + 1) n K) r

theorem stabilisation_ι : FramedBordV.stabilisation r (n + 1) n K ≫ ι K (r + 1) = ι K r := by
  rw [← Functor.ofSequence_map_homOfLE_succ (X := fun r => FramedBordV r (n + 1) n K)
    (fun r => FramedBordV.stabilisation r (n + 1) n K) r]
  exact colimit.w _ _

theorem ι_forget : ι univ r ≫ BordFF.forget n = FramedBordV.forget r (n + 1) n univ :=
  colimit.ι_desc _ _

variable {K} {K' K'' : Set (FramedFunction (𝓡 (n + 1)) (EuclideanSpace ℝ (Fin (n + 1))))}

theorem ι_ofSubset (h : K ⊆ K') : ι K r ≫ ofSubset h = FramedBordV.ofSubset r n h ≫ ι K' r :=
  ι_colimMap _ _

theorem ofSubset_comp (h : K ⊆ K') (h' : K' ⊆ K'') :
    ofSubset h ≫ ofSubset h' = ofSubset (h.trans h') := by
  refine colimit.hom_ext fun r => ?_
  change ι K r ≫ ofSubset h ≫ ofSubset h' = ι K r ≫ ofSubset _
  rw [← Category.assoc, ι_ofSubset, Category.assoc, ι_ofSubset, ι_ofSubset]
  rfl

theorem ofSubset_refl : ofSubset (subset_refl K) = 𝟙 _ := by
  refine colimit.hom_ext fun r => ?_
  change ι K r ≫ ofSubset _ = ι K r ≫ 𝟙 _
  rw [ι_ofSubset, Category.comp_id]
  rfl

/-- Framed functions of equal classes give the same bordisms with framed functions. -/
theorem isIso_ofSubset (h : K ⊆ K') (h' : K' ⊆ K) : IsIso (ofSubset h) :=
  ⟨ofSubset h', (ofSubset_comp h h').trans ofSubset_refl, (ofSubset_comp h' h).trans ofSubset_refl⟩

/-- The forgetful functor on a stage of a step of the index filtration. -/
theorem ι_inclusion_forget {k : ℤ}
    (σ : ((FramedBordV r (n + 1) n {G | G.IsKTypical k}).obj X).obj L) :
    ((TypicalBord.inclusion n k ≫ BordFF.forget n).app X).app L (((ι _ r).app X).app L σ) =
      ((FramedBordV.forget r (n + 1) n _).app X).app L σ := by
  have h1 := congrArg (fun f => (f.app X).app L σ) (ι_ofSubset r (subset_univ {G | G.IsKTypical k}))
  have h2 := congrArg (fun f => (f.app X).app L (σ.ofSubset (subset_univ _))) (ι_forget (n := n) r)
  exact (congrArg (((BordFF.forget n).app X).app L) h1).trans h2

/-- Every simplex comes from a stage. -/
theorem exists_ι (p : ((FramedBord n K).obj X).obj L) :
    ∃ r σ, ((ι K r).app X).app L σ = p := by
  let E : ((Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) ⥤ Type :=
    (evaluation _ SSet.{0}).obj X ⋙ (evaluation SimplexCategoryᵒᵖ Type).obj L
  obtain ⟨r, σ, hσ⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves E (colimit.isColimit (Functor.ofSequence
      (X := fun r => FramedBordV r (n + 1) n K) fun r =>
        FramedBordV.stabilisation r (n + 1) n K))) p
  exact ⟨r, σ, hσ⟩

/-- The bordisms with framed functions in `ℝ^r × ℝ^(n+1)` are contained in the colimit. -/
theorem ι_injective : Function.Injective (((ι K r).app X).app L) := fun σ τ h => by
  let E : ((Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) ⥤ Type :=
    (evaluation _ SSet.{0}).obj X ⋙ (evaluation SimplexCategoryᵒᵖ Type).obj L
  let D := Functor.ofSequence (X := fun r => FramedBordV r (n + 1) n K) fun r =>
    FramedBordV.stabilisation r (n + 1) n K
  obtain ⟨r', f, h1⟩ := (Types.FilteredColimit.isColimit_eq_iff' (isColimitOfPreserves E
    (colimit.isColimit D)) σ τ).1 h
  suffices h2 : ∀ r' (h : r ≤ r'), Function.Injective ((D ⋙ E).map (homOfLE h)) from
    h2 _ (leOfHom f) h1
  intro r' h
  induction r', h using Nat.le_induction with
  | base =>
    rw [show homOfLE (le_refl r) = 𝟙 r from rfl, CategoryTheory.Functor.map_id]
    exact fun _ _ => id
  | succ r' hr ih =>
    have h2 : (D ⋙ E).map (homOfLE (Nat.le_succ r')) =
        E.map (FramedBordV.stabilisation r' (n + 1) n K) :=
      congrArg E.map (Functor.ofSequence_map_homOfLE_succ _ _)
    rw [← homOfLE_comp hr (Nat.le_succ r'), Functor.map_comp, h2]
    exact FramedBordSimplex.stabilize_injective.comp ih

/-- A simplex from a stage comes from every later stage. -/
theorem exists_ι_of_le {r r' : ℕ} (h : r ≤ r') (σ : ((FramedBordV r (n + 1) n K).obj X).obj L) :
    ∃ τ, ((ι K r').app X).app L τ = ((ι K r).app X).app L σ := by
  induction r', h using Nat.le_induction with
  | base => exact ⟨σ, rfl⟩
  | succ r' _ ih =>
    obtain ⟨τ, hτ⟩ := ih
    refine ⟨((FramedBordV.stabilisation r' (n + 1) n K).app X).app L τ, ?_⟩
    rw [← hτ, ← stabilisation_ι K r']
    rfl

/-- Two simplices come from a common stage. -/
theorem exists_ι₂ (p q : ((FramedBord n K).obj X).obj L) :
    ∃ r σ τ, ((ι K r).app X).app L σ = p ∧ ((ι K r).app X).app L τ = q := by
  obtain ⟨r, σ, rfl⟩ := exists_ι p
  obtain ⟨r', τ, rfl⟩ := exists_ι q
  obtain ⟨σ', h⟩ := exists_ι_of_le (le_max_left r r') σ
  obtain ⟨τ', h'⟩ := exists_ι_of_le (le_max_right r r') τ
  exact ⟨_, σ', τ', h, h'⟩

/-- The bordisms with framed functions of the class `K` are among those with framed functions of a
greater class. -/
theorem ofSubset_injective (h : K ⊆ K') : Function.Injective (((ofSubset h).app X).app L) := by
  intro p q hpq
  obtain ⟨r, σ, τ, rfl, rfl⟩ := exists_ι₂ p q
  have h1 := fun ρ => congrArg (fun f => (f.app X).app L ρ) (ι_ofSubset r h)
  have h2 : σ.ofSubset h = τ.ofSubset h := ι_injective r ((h1 σ).symm.trans (hpq.trans (h1 τ)))
  obtain ⟨h3, h4, h5⟩ := FramedBordSimplex.ext_frame_iff.1 h2
  exact congrArg _ (FramedBordSimplex.ext_frame h3 h4 h5)

end FramedBord

end Published5
