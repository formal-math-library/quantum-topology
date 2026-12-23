import Canon.Lemmas.InfinityCat.CoCartesianMarkedExtension
import Canon.Lemmas.RefinedNotions.StrongArrows.Evaluation

/-!
# Extension of families of marked maps

Suppose that marked maps to a fibration extend stably from a simplicial subset `A` of `B` to `B`.
Then families of maps with parameters in a simplicial set `K` and with marked values at the vertices
of `K` extend as well, with given values on a simplicial subset of `K`. The same holds for maps to
the strong arrows.

## Main results

* `RefinedNotions.exists_family_extension`
* `RefinedNotions.exists_strongHom_extension`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite HigherCat InfinityCat
open CartesianMonoidalCategory (fst snd lift)
open ComparisonTheorems.TCPresentation.StrongArrows

namespace RefinedNotions

/-- The value at a vertex of a map into the maps from `K`, on edges. -/
theorem comp_evalVertex_app {K T X : SSet.{u}} (h : T ⟶ (ihom K).obj X) (v : K _⦋0⦌)
    (x : T _⦋1⦌) :
    (h ≫ evalVertex X v).app _ x = (MonoidalClosed.uncurry h).app _ (K.σ 0 v, x) :=
  (congrArg (fun φ => φ.app _ x) (comp_evalVertex h v)).trans
    (congrArg (fun z => (MonoidalClosed.uncurry h).app _ (z, x)) (const_app_one v x))

variable {B K T X S : SSet.{u}} {A : B.Subcomplex} {M : Set (B _⦋1⦌)} {w : B ⟶ S} {p : X ⟶ S}

/-- Stably extendable marked maps extend as families with parameters in `K`, with given values on a
part of the parameters. -/
theorem exists_family_extension (h : IsStablyExtendable p A M w) (D : K.Subcomplex)
    {T' : T.Subcomplex} (f : (A.unionProd T' : SSet.{u}) ⟶ (ihom K).obj X)
    (e : B ⊗ T ⟶ (ihom (D : SSet.{u})).obj X)
    (hfe : f ≫ (MonoidalClosed.pre D.ι).app X = (A.unionProd T').ι ≫ e)
    (hf : f ≫ (ihom K).map p =
      (A.unionProd T').ι ≫ fst B T ≫ w ≫ MonoidalClosed.curry (snd K S))
    (he : e ≫ (ihom _).map p = fst B T ≫ w ≫ MonoidalClosed.curry (snd _ S))
    (hfM : ∀ x : (A.unionProd T' : SSet.{u}) _⦋1⦌, x.1 ∈ markProd M (∅ : Set (T _⦋1⦌)) →
      ∀ v : K _⦋0⦌, IsCoCartesianEdge p ((f ≫ evalVertex X v).app _ x))
    (heM : ∀ x ∈ markProd M (∅ : Set (T _⦋1⦌)), ∀ v : (D : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge p ((e ≫ evalVertex X v).app _ x)) :
    ∃ F : B ⊗ T ⟶ (ihom K).obj X, (A.unionProd T').ι ≫ F = f ∧
      F ≫ (MonoidalClosed.pre D.ι).app X = e ∧
        F ≫ (ihom K).map p = fst B T ≫ w ≫ MonoidalClosed.curry (snd K S) := by
  let U := A.unionProd T'
  let P : (B ⊗ (K ⊗ T)).Subcomplex := U.preimage (lift (fst _ _) (snd _ _ ≫ snd _ _))
  let Q : (B ⊗ (K ⊗ T)).Subcomplex := D.preimage (snd _ _ ≫ fst _ _)
  have hPQ : A.unionProd (D.unionProd T') ≤ P ⊔ Q := by
    rintro Δ ⟨b, k, t⟩ hx
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with hx | hx
    · rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with hx | hx
      · exact Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hx))
      · exact Or.inr hx
    · exact Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hx))
  have hQP {Δ : SimplexCategoryᵒᵖ} {x : (B ⊗ (K ⊗ T)).obj Δ} (hx : x ∈ P.obj Δ ∨ x ∈ Q.obj Δ) :
      x ∈ (A.unionProd (D.unionProd T')).obj Δ := by
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
    rcases hx with hx | hx
    · rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with hx | hx
      · exact Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hx))
      · exact Or.inr hx
    · exact Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hx))
  let fP : (P : SSet.{u}) ⟶ X := lift (P.ι ≫ snd _ _ ≫ fst _ _)
    (Subcomplex.lift (P.ι ≫ lift (fst _ _) (snd _ _ ≫ snd _ _)) (by
      rintro Δ _ ⟨x, rfl⟩
      exact x.2)) ≫ MonoidalClosed.uncurry f
  let fQ : (Q : SSet.{u}) ⟶ X := lift (Subcomplex.lift (Q.ι ≫ snd _ _ ≫ fst _ _) (by
      rintro Δ _ ⟨x, rfl⟩
      exact x.2)) (Q.ι ≫ lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ MonoidalClosed.uncurry e
  have hfe' : D.ι ▷ _ ≫ MonoidalClosed.uncurry f = _ ◁ U.ι ≫ MonoidalClosed.uncurry e := by
    refine MonoidalClosed.curry_injective ?_
    rw [← MonoidalClosed.curry_pre_app, MonoidalClosed.curry_uncurry,
      MonoidalClosed.curry_natural_left, MonoidalClosed.curry_uncurry, hfe]
  have hf' : MonoidalClosed.uncurry f ≫ p = snd _ _ ≫ U.ι ≫ fst B T ≫ w := by
    rw [← MonoidalClosed.uncurry_natural_right, hf]
    simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.whiskerLeft_snd_assoc]
    rfl
  have he' : MonoidalClosed.uncurry e ≫ p = snd _ _ ≫ fst B T ≫ w := by
    rw [← MonoidalClosed.uncurry_natural_right, he]
    simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.whiskerLeft_snd_assoc]
  obtain ⟨k, hkP, hkQ⟩ := exists_desc_sup P Q fP fQ fun Δ ⟨b, y, t⟩ hP hQ =>
    congrArg (fun φ => φ.app Δ (⟨y, hQ⟩, ⟨(b, t), hP⟩)) hfe'
  obtain ⟨G, hG, hGp, -⟩ := h (K ⊗ T) (D.unionProd T') (Subcomplex.homOfLE hPQ ≫ k) (by
      ext Δ ⟨⟨b, y, t⟩, hx⟩
      rcases hPQ Δ hx with hx | hx
      · exact (congrArg (p.app Δ) (hkP Δ _ hx)).trans
          (congrArg (fun φ => φ.app Δ (y, ⟨(b, t), hx⟩)) hf')
      · exact (congrArg (p.app Δ) (hkQ Δ _ hx)).trans
          (congrArg (fun φ => φ.app Δ (⟨y, hx⟩, (b, t))) he')) (by
      rintro ⟨⟨b, y, t⟩, hx⟩ (⟨hb, ⟨v, s⟩, hs⟩ | h)
      · obtain ⟨rfl, rfl⟩ : y = K.σ 0 v ∧ t = T.σ 0 s :=
          ⟨congrArg Prod.fst hs, congrArg Prod.snd hs⟩
        rcases hPQ _ hx with hx | hx
        · exact (congrArg (IsCoCartesianEdge p) ((comp_evalVertex_app f v _).trans
            (hkP _ _ hx).symm)).mp (hfM ⟨(b, T.σ 0 s), hx⟩ (Or.inl ⟨hb, s, rfl⟩) v)
        · have hv : v ∈ D.obj (op ⦋0⦌) :=
            δ_comp_σ_self_apply (i := (0 : Fin 1)) v ▸ D.map (SimplexCategory.δ 0).op hx
          exact (congrArg (IsCoCartesianEdge p) ((comp_evalVertex_app e ⟨v, hv⟩ _).trans
            (hkQ _ _ hx).symm)).mp (heM (b, T.σ 0 s) (Or.inl ⟨hb, s, rfl⟩) ⟨v, hv⟩)
      · exact absurd h.1 (Set.notMem_empty _))
  refine ⟨MonoidalClosed.curry (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ G),
    ?_, ?_, ?_⟩
  · refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    ext Δ ⟨y, ⟨⟨b, t⟩, hx⟩⟩
    exact (congrArg (fun φ => φ.app Δ ⟨(b, y, t), hQP (Or.inl hx)⟩) hG).trans (hkP Δ _ hx)
  · rw [MonoidalClosed.curry_pre_app]
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_curry]
    ext Δ ⟨⟨y, hy⟩, b, t⟩
    exact (congrArg (fun φ => φ.app Δ ⟨(b, y, t), hQP (Or.inr hy)⟩) hG).trans (hkQ Δ _ hy)
  · rw [← MonoidalClosed.curry_natural_right]
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_curry, Category.assoc, hGp]
    simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.whiskerLeft_snd_assoc]
    rfl

variable {m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {l : Fin m → SimplexCategory}

/-- The strong arrows are constant over the pointed finite sets. -/
private theorem strongArrows_ι_map (v : K _⦋0⦌) :
    (strongArrows π K l).ι ≫ (ihom K).map (π.app (op l)) =
      ((strongArrows π K l).ι ≫ evalVertex (𝒱.obj (op l)) v ≫ π.app (op l)) ≫
        MonoidalClosed.curry (snd K NFin.{u}) := by
  have hv : MonoidalClosed.curry (snd K NFin.{u}) ≫ evalVertex NFin.{u} v = 𝟙 _ := by
    rw [comp_evalVertex, MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.lift_snd]
  refine Eq.trans ?_ (congrArg (fun z => ((strongArrows π K l).ι ≫ z) ≫ _)
    (map_evalVertex (π.app (op l)) v))
  ext Δ ⟨x, hx⟩
  obtain ⟨z, hz⟩ := hx.1
  change ((ihom K).map (π.app (op l))).app Δ x = (MonoidalClosed.curry (snd K NFin.{u})).app Δ
    ((evalVertex NFin.{u} v).app Δ (((ihom K).map (π.app (op l))).app Δ x))
  rw [← hz]
  exact congrArg (fun φ => (MonoidalClosed.curry (snd K NFin.{u})).app Δ (φ.app Δ z)) hv.symm

variable
  (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))

include hdeg

/-- Marked maps to strong arrows extend if they do in the rows; a map to strong arrows is marked if
its values at the vertices are. -/
theorem exists_strongHom_extension {w : B ⟶ NFin.{u}}
    (h₀ : IsStablyExtendable (π.app (op (zeroIndex m)) : 𝒱.obj (op (zeroIndex m)) ⟶ NFin.{u}) A M w)
    (hl : IsStablyExtendable (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}) A M w) {T' : T.Subcomplex}
    {v₀ : K _⦋0⦌} (f : (A.unionProd T' : SSet.{u}) ⟶ (strongArrows π K l : SSet.{u}))
    (hf : f ≫ strongProj π K l v₀ = (A.unionProd T').ι ≫ fst B T ≫ w)
    (hfM : ∀ x : (A.unionProd T' : SSet.{u}) _⦋1⦌, x.1 ∈ markProd M (∅ : Set (T _⦋1⦌)) →
      ∀ v, IsCoCartesianEdge (π.app (op (zeroIndex m))) ((f ≫ strongEval π K l v).app _ x)) :
    ∃ F : B ⊗ T ⟶ (strongArrows π K l : SSet.{u}), (A.unionProd T').ι ≫ F = f ∧
      F ≫ strongProj π K l v₀ = fst B T ≫ w ∧ ∀ x ∈ markProd M (∅ : Set (T _⦋1⦌)), ∀ v,
        IsCoCartesianEdge (π.app (op (zeroIndex m))) ((F ≫ strongEval π K l v).app _ x) := by
  choose e he₁ he₂ heM using fun v => h₀ T T' (f ≫ strongEval π K l v)
    (by rw [Category.assoc, strongEval_over v₀, hf]) fun x hx => hfM x hx v
  obtain ⟨g, hg, hge, hgp⟩ := exists_family_extension hl (vertexPart K)
    (f ≫ (strongArrows π K l).ι) (vertexFamily fun v => e v ≫ 𝒱.map (toZero l).op)
    (vertexPart_hom_ext fun v => by
      rw [Category.assoc, Category.assoc, pre_vertexPart_evalVertex, Category.assoc,
        vertexFamily_evalVertex, ← Category.assoc _ (e v), he₁, Category.assoc,
        strongEval_comp_map])
    ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (strongArrows_ι_map v₀)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hf).trans (by simp)))))
    (vertexPart_hom_ext fun v => by
      rw [Category.assoc, map_evalVertex, ← Category.assoc, vertexFamily_evalVertex, Category.assoc,
        Category.assoc, Category.assoc, curry_snd_evalVertex, Category.comp_id]
      exact (congrArg (e v ≫ ·) (map_toZero_comp_app π l)).trans (he₂ v))
    (fun x hx v => by
      have h := congrArg (fun φ => (f ≫ φ).app _ x) (strongEval_comp_map π K l v)
      exact h ▸ hdeg l _ (hfM x hx v))
    (fun x hx v => by
      have h := congrArg (fun φ => φ.app _ x) (vertexFamily_evalVertex
        (fun v => e v ≫ 𝒱.map (toZero l).op) v.1)
      exact (congrArg (IsCoCartesianEdge _) h).mpr (hdeg l _ (heM v.1 x hx)))
  obtain ⟨F, hF, hFe⟩ := exists_strongHom (g := g) (e := e) (w := fst B T ≫ w)
    (hgp.trans (by simp)) fun v => by
      rw [← pre_vertexPart_evalVertex, ← Category.assoc, hge, vertexFamily_evalVertex]
  refine ⟨F, ?_, ?_, fun x hx v => hFe v ▸ heM v x hx⟩
  · rw [← cancel_mono (strongArrows π K l).ι, Category.assoc, hF, hg]
  · rw [← strongEval_over v₀ v₀, ← Category.assoc, hFe, he₂]

end RefinedNotions
