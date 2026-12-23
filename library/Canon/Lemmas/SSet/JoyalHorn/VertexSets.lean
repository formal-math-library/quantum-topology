import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.Order.UpperLower.Principal

/-!
# Unions of faces by sets of vertices

A lower set of sets of vertices cuts a union of faces out of a standard simplex. Maps on such a
union lift against an inner fibration over one more face, if with it exactly the face and its
facet opposite to an inner vertex are new, and more generally if the horn so given has a filler.
-/

open CategoryTheory Simplicial Opposite

namespace SSet.JoyalHorn

universe u

open stdSimplex

variable {n : ℕ}

/-- The set of vertices of a simplex of a standard simplex. -/
def vertices {m : SimplexCategoryᵒᵖ} (x : (Δ[n] : SSet.{u}).obj m) : Finset (Fin (n + 1)) :=
  Finset.univ.image (asOrderHom x)

theorem mem_vertices {m : SimplexCategoryᵒᵖ} {x : (Δ[n] : SSet.{u}).obj m} {i : Fin (n + 1)} :
    i ∈ vertices x ↔ ∃ j, asOrderHom x j = i := by
  simp [vertices]

theorem vertices_map_subset {m m' : SimplexCategoryᵒᵖ} (a : m ⟶ m')
    (x : (Δ[n] : SSet.{u}).obj m) : vertices ((Δ[n] : SSet.{u}).map a x) ⊆ vertices x := by
  intro i hi
  obtain ⟨j, rfl⟩ := mem_vertices.1 hi
  exact mem_vertices.2 ⟨a.unop.toOrderHom j, rfl⟩

theorem vertices_map {d : ℕ} (f : ⦋d⦌ ⟶ ⦋n⦌) {m : SimplexCategoryᵒᵖ}
    (x : (Δ[d] : SSet.{u}).obj m) :
    vertices ((stdSimplex.map f).app m x) = (vertices x).image f.toOrderHom := by
  rw [vertices, vertices, Finset.image_image]
  rfl

/-- The simplices of a standard simplex whose sets of vertices lie in a lower set. -/
def ofVertices (𝓕 : LowerSet (Finset (Fin (n + 1)))) : (Δ[n] : SSet.{u}).Subcomplex where
  obj _ := {x | vertices x ∈ 𝓕}
  map a x hx := 𝓕.lower (vertices_map_subset a x) hx

theorem ofVertices_mono {𝓕 𝓕' : LowerSet (Finset (Fin (n + 1)))} (h : 𝓕 ≤ 𝓕') :
    ofVertices.{u} 𝓕 ≤ ofVertices 𝓕' :=
  fun _ _ hx ↦ h hx

theorem ofVertices_sup_Iic (𝓕 : LowerSet (Finset (Fin (n + 1)))) (T : Finset (Fin (n + 1))) :
    ofVertices.{u} (𝓕 ⊔ LowerSet.Iic T) = ofVertices 𝓕 ⊔ face T := by
  ext m x
  exact Iff.rfl

/-- Maps on a subcomplex and on a simplicial set mapped injectively which agree on the overlap
glue, over a map on the whole. -/
theorem exists_glue {B K S S' : SSet.{u}} {F : S ⟶ S'} (A : B.Subcomplex) (g : K ⟶ B)
    [Mono g] (φ : (A : SSet.{u}) ⟶ S) (τ : K ⟶ S)
    (h : ∀ (m : SimplexCategoryᵒᵖ) (y : K.obj m) (hy : g.app m y ∈ A.obj m),
      φ.app m ⟨_, hy⟩ = τ.app m y)
    (v : B ⟶ S') (hφ : φ ≫ F = A.ι ≫ v) (hτ : τ ≫ F = g ≫ v) :
    ∃ ψ : ((A ⊔ Subcomplex.range g : B.Subcomplex) : SSet.{u}) ⟶ S,
      Subcomplex.homOfLE le_sup_left ≫ ψ = φ ∧ ψ ≫ F = (A ⊔ Subcomplex.range g).ι ≫ v ∧
        Subcomplex.toRange g ≫ Subcomplex.homOfLE le_sup_right ≫ ψ = τ := by
  have sq : Subcomplex.BicartSq (A ⊓ Subcomplex.range g) A (Subcomplex.range g) (A ⊔ Subcomplex.range g) := ⟨rfl, rfl⟩
  have w : Subcomplex.homOfLE sq.le₁₂ ≫ φ = Subcomplex.homOfLE sq.le₁₃ ≫ inv (Subcomplex.toRange g) ≫ τ := by
    ext m ⟨x, hx, y, rfl⟩
    have e : (inv (Subcomplex.toRange g)).app m ((Subcomplex.toRange g).app m y) = y := by
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, IsIso.hom_inv_id]
      rfl
    exact (h m y hx).trans (congrArg (τ.app m) e.symm)
  refine ⟨sq.isPushout.desc φ (inv (Subcomplex.toRange g) ≫ τ) w, sq.isPushout.inl_desc _ _ w, ?_,
    (congrArg (Subcomplex.toRange g ≫ ·) (sq.isPushout.inr_desc _ _ w)).trans (IsIso.hom_inv_id_assoc _ _)⟩
  apply sq.isPushout.hom_ext
  · rw [sq.isPushout.inl_desc_assoc]
    exact hφ
  · rw [sq.isPushout.inr_desc_assoc, Category.assoc, hτ]
    exact IsIso.inv_hom_id_assoc (Subcomplex.toRange g) ((Subcomplex.range g).ι ≫ v)

variable {S S' : SSet.{u}} {F : S ⟶ S'}

/-- A map on a union of faces lifts over one more face adding exactly that face and one of its
facets, if the horn so given has a lift. -/
theorem exists_lift_attachFace {n d : ℕ} (𝓕 : LowerSet (Finset (Fin (n + 1))))
    (T : Finset (Fin (n + 1))) (e : Fin (d + 1) ↪o Fin (n + 1)) (he : Finset.univ.image e = T)
    (i₀ : Fin (d + 1)) (hT : T.erase (e i₀) ∉ 𝓕)
    (hA : ∀ i ∈ T, i ≠ e i₀ → T.erase i ∈ 𝓕)
    (φ : (ofVertices.{u} 𝓕 : SSet.{u}) ⟶ S) (v : (Δ[n] : SSet.{u}) ⟶ S')
    (w : φ ≫ F = (ofVertices 𝓕).ι ≫ v) (P : ((Δ[d] : SSet.{u}) ⟶ S) → Prop)
    (fill : ∀ σ : (Λ[d, i₀] : SSet.{u}) ⟶ S,
      (∀ (m : SimplexCategoryᵒᵖ) (y : (Λ[d, i₀] : SSet.{u}).obj m)
        (hy : (stdSimplex.map (SimplexCategory.Hom.mk e.toOrderHom)).app m y.1 ∈
          (ofVertices.{u} 𝓕).obj m), σ.app m y = φ.app m ⟨_, hy⟩) →
      σ ≫ F = (Λ[d, i₀] : (Δ[d] : SSet.{u}).Subcomplex).ι ≫
        stdSimplex.map (SimplexCategory.Hom.mk e.toOrderHom) ≫ v →
      ∃ τ : (Δ[d] : SSet.{u}) ⟶ S, (Λ[d, i₀] : (Δ[d] : SSet.{u}).Subcomplex).ι ≫ τ = σ ∧
        τ ≫ F = stdSimplex.map (SimplexCategory.Hom.mk e.toOrderHom) ≫ v ∧ P τ) :
    ∃ ψ : (ofVertices.{u} (𝓕 ⊔ LowerSet.Iic T) : SSet.{u}) ⟶ S,
      Subcomplex.homOfLE (ofVertices_mono le_sup_left) ≫ ψ = φ ∧
        ψ ≫ F = (ofVertices (𝓕 ⊔ LowerSet.Iic T)).ι ≫ v ∧
        ∃ τ, P τ ∧ ∀ (m : SimplexCategoryᵒᵖ) (y : (Δ[d] : SSet.{u}).obj m) (hy),
          ψ.app m ⟨(stdSimplex.map (SimplexCategory.Hom.mk e.toOrderHom)).app m y, hy⟩ =
            τ.app m y := by
  let g : (Δ[d] : SSet.{u}) ⟶ Δ[n] := stdSimplex.map (SimplexCategory.Hom.mk e.toOrderHom)
  have : ∀ m, Function.Injective (g.app m) := fun m x y h ↦ by
    refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
      fun i ↦ e.injective ?_)))
    exact congrArg (fun z : (Δ[n] : SSet.{u}).obj m ↦ asOrderHom z i) h
  have : Mono g := by
    have : ∀ m, Mono (g.app m) := fun m ↦ (mono_iff_injective _).2 (this m)
    exact NatTrans.mono_of_mono_app g
  have hd : T.card = d + 1 := by
    rw [← he, Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  have hrange : Subcomplex.range g = face T := by
    rw [Subcomplex.range_eq_ofSimplex, yonedaEquiv_map]
    obtain rfl : e = T.orderEmbOfFin hd :=
      Finset.orderEmbOfFin_unique' hd fun i ↦ he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact (face_eq_ofSimplex T d (T.orderIsoOfFin hd)).symm
  have hhorn : (ofVertices 𝓕).preimage g = Λ[d, i₀] := by
    ext ⟨⟨m⟩⟩ y
    change vertices (g.app _ y) ∈ 𝓕 ↔ Set.range (asOrderHom y) ∪ {i₀} ≠ Set.univ
    rw [vertices_map]
    constructor
    · intro hy h
      refine hT (𝓕.lower (fun i hi ↦ ?_) hy)
      obtain ⟨hij, hi⟩ := Finset.mem_erase.1 hi
      obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 (he.symm ▸ hi)
      rcases Set.eq_univ_iff_forall.1 h i' with h' | h'
      · exact Finset.mem_image_of_mem _ (mem_vertices.2 h')
      · exact (hij (by rw [Set.mem_singleton_iff.1 h'])).elim
    · intro h
      obtain ⟨l, hl⟩ := (Set.ne_univ_iff_exists_notMem _).1 h
      simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or] at hl
      refine 𝓕.lower ?_ (hA (e l) (he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ l))
        fun h ↦ hl.2 (e.injective h))
      intro i hi
      obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hi
      refine Finset.mem_erase.2 ⟨fun h ↦ hl.1 ?_, he ▸ Finset.mem_image_of_mem _ (by simp)⟩
      obtain ⟨p, hp⟩ := mem_vertices.1 hi'
      exact ⟨p, hp.trans (e.injective h)⟩
  let σ : (Λ[d, i₀] : SSet.{u}) ⟶ S :=
    Subcomplex.homOfLE hhorn.ge ≫ (ofVertices 𝓕).fromPreimage g ≫ φ
  obtain ⟨τ, hτ, hτF, hP⟩ := fill σ (fun m y hy ↦ rfl) (by
    rw [Category.assoc, Category.assoc, w]
    rfl)
  have hagree : ∀ (m : SimplexCategoryᵒᵖ) (y : (Δ[d] : SSet.{u}).obj m)
      (hy : g.app m y ∈ (ofVertices 𝓕).obj m), φ.app m ⟨_, hy⟩ = τ.app m y := fun m y hy ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app hτ m) ⟨y, hhorn.le m hy⟩).symm
  obtain ⟨ψ, hψ, hψF, hψg⟩ := exists_glue (ofVertices 𝓕) g φ τ hagree v w hτF
  have hle : ofVertices.{u} (𝓕 ⊔ LowerSet.Iic T) ≤ ofVertices 𝓕 ⊔ Subcomplex.range g := by
    rw [hrange, ofVertices_sup_Iic]
  refine ⟨Subcomplex.homOfLE hle ≫ ψ, ?_, ?_, τ, hP, fun m y hy ↦ ?_⟩
  · exact hψ
  · rw [Category.assoc, hψF]
    rfl
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hψg m) y

/-- A map on a union of faces lifts over one more face if this adds exactly that face and its
facet opposite to an inner vertex. -/
theorem exists_lift_insertFace [InnerFibration F] {n : ℕ}
    (𝓕 : LowerSet (Finset (Fin (n + 1)))) (T : Finset (Fin (n + 1))) {j : Fin (n + 1)}
    (hj : j ∈ T) (hlo : ∃ a ∈ T, a < j) (hhi : ∃ b ∈ T, j < b) (hT : T.erase j ∉ 𝓕)
    (hA : ∀ i ∈ T, i ≠ j → T.erase i ∈ 𝓕)
    (φ : (ofVertices.{u} 𝓕 : SSet.{u}) ⟶ S) (v : (Δ[n] : SSet.{u}) ⟶ S')
    (w : φ ≫ F = (ofVertices 𝓕).ι ≫ v) :
    ∃ ψ : (ofVertices.{u} (𝓕 ⊔ LowerSet.Iic T) : SSet.{u}) ⟶ S,
      Subcomplex.homOfLE (ofVertices_mono le_sup_left) ≫ ψ = φ ∧
        ψ ≫ F = (ofVertices (𝓕 ⊔ LowerSet.Iic T)).ι ≫ v := by
  obtain ⟨d, hd⟩ : ∃ d, T.card = d + 1 := ⟨T.card - 1, by
    have := Finset.card_pos.2 ⟨j, hj⟩
    omega⟩
  let e := T.orderEmbOfFin hd
  have he : Finset.univ.image e = T := Finset.image_orderEmbOfFin_univ T hd
  have hmem : ∀ i ∈ T, ∃ i', e i' = i := fun i hi ↦ by
    rw [← he] at hi
    simpa using hi
  obtain ⟨i₀, rfl⟩ := hmem j hj
  obtain ⟨a, ha, haj⟩ := hlo
  obtain ⟨b, hb, hjb⟩ := hhi
  obtain ⟨a', rfl⟩ := hmem a ha
  obtain ⟨b', rfl⟩ := hmem b hb
  have ha' := e.lt_iff_lt.1 haj
  have hb' := e.lt_iff_lt.1 hjb
  obtain ⟨ψ, hψ, hψF, -⟩ := exists_lift_attachFace 𝓕 T e he i₀ hT hA φ v w (fun _ ↦ True)
    fun σ _ hσ ↦ by
      have := mem_innerFibrations F _ (horn_ι_mem_innerHornInclusions.{u}
        (lt_of_le_of_lt (Fin.zero_le a') ha') (lt_of_lt_of_le hb' (Fin.le_last b')))
      have sq : CommSq σ (Λ[d, i₀] : (Δ[d] : SSet.{u}).Subcomplex).ι F
          (stdSimplex.map (SimplexCategory.Hom.mk e.toOrderHom) ≫ v) := ⟨hσ⟩
      exact ⟨sq.lift, sq.fac_left, sq.fac_right, trivial⟩
  exact ⟨ψ, hψ, hψF⟩

end SSet.JoyalHorn
