import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeSpaceRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RightFibrationContractible

/-!
# Restriction of cocones in a parameter

Let `B₀ ⊆ B` and let `G` be a map on `T × B`. If cocones extend from `B₀` to `B` at every vertex
of `T`, they extend from `T × B₀` to `T × B`. Over a simplex of `T` cocones are first extended
from the horn at the last vertex, along the deformation onto it, and then moved on the face
opposite to that vertex by a homotopy built by induction on the dimension.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {B X : SSet.{u}}

/-- Cocones under `F` extend from a subcomplex, relative to every inclusion of cone points. -/
def ExtendsCocones (A : B.Subcomplex) (F : B ⟶ X) : Prop :=
  ∀ {W : SSet.{u}} (W' : W.Subcomplex) (a : W ⟶ X)
    (k : (A.unionProd W' : SSet.{u}) ⊗ Δ[1] ⟶ X),
    ι₀ ≫ k = (A.unionProd W').ι ≫ fst _ _ ≫ F → ι₁ ≫ k = (A.unionProd W').ι ≫ snd _ _ ≫ a →
      ∃ G : (B ⊗ W) ⊗ Δ[1] ⟶ X, ι₀ ≫ G = fst _ _ ≫ F ∧ ι₁ ≫ G = snd _ _ ≫ a ∧
        (A.unionProd W').ι ▷ Δ[1] ≫ G = k

variable {T : SSet.{u}} {B₀ : B.Subcomplex} {G : T ⊗ B ⟶ X}

/-- Over a point, extension of cocones is extension at that vertex. -/
theorem extendsCocones_zero (σ : Δ[0] ⟶ T)
    (h : ExtendsCocones B₀ (lift (const (yonedaEquiv σ)) (𝟙 B) ≫ G)) :
    ExtendsCocones ((∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).unionProd B₀) (σ ▷ B ≫ G) := by
  intro W W' a k k₀ k₁
  let A := (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).unionProd B₀
  let p : B ⊗ W ⟶ ((Δ[0] : SSet.{u}) ⊗ B) ⊗ W := lift (stdSimplex.isTerminalObj₀.from B) (𝟙 B) ▷ W
  let j : (B₀.unionProd W' : SSet.{u}) ⟶ (A.unionProd W' : SSet.{u}) :=
    Subcomplex.lift ((B₀.unionProd W').ι ≫ p) (by
      rintro m - ⟨⟨x, hx⟩, rfl⟩
      rcases hx with ⟨-, hw⟩ | ⟨hb, -⟩
      exacts [Or.inl ⟨trivial, hw⟩, Or.inr ⟨Or.inl ⟨trivial, hb⟩, trivial⟩])
  have hσ : lift (const (yonedaEquiv σ)) (𝟙 B) =
      lift (stdSimplex.isTerminalObj₀.from B) (𝟙 B) ≫ σ ▷ B := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun b ↦ ?_
    refine Prod.ext ?_ rfl
    exact (NatTrans.naturality_apply σ _ _).symm.trans
      (congrArg (σ.app m) (eq_of_stdSimplex_zero _ _))
  obtain ⟨G', hG₀, hG₁, hG⟩ := h W' a (j ▷ Δ[1] ≫ k)
    (by rw [ι₀_comp_assoc, k₀, hσ]; exact SSet.hom_ext fun _ ↦ rfl)
    (by rw [ι₁_comp_assoc, k₁]; exact SSet.hom_ext fun _ ↦ rfl)
  have eq : ∀ {m} (z : (((Δ[0] : SSet.{u}) ⊗ B) ⊗ W).obj m), p.app m (z.1.2, z.2) = z :=
    fun z ↦ Prod.ext (Prod.ext (eq_of_stdSimplex_zero _ _) rfl) rfl
  refine ⟨(snd _ _ ▷ W) ▷ Δ[1] ≫ G', ?_, ?_, ?_⟩
  · rw [ι₀_comp_assoc, hG₀, hσ]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    exact congrArg (fun y ↦ G.app m ((σ ▷ B).app m y)) (congrArg Prod.fst (eq z))
  · rw [ι₁_comp_assoc, hG₁]
    exact SSet.hom_ext fun _ ↦ rfl
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨z, hz⟩, e⟩ ↦ ?_
    have hz' : ((z.1.2, z.2) : (B ⊗ W).obj m) ∈ (B₀.unionProd W').obj m := by
      rcases hz with ⟨-, hw⟩ | ⟨⟨-, hb⟩ | ⟨hs, -⟩, -⟩
      · exact Or.inl ⟨trivial, hw⟩
      · exact Or.inr ⟨hb, trivial⟩
      · rw [boundary_zero] at hs
        exact hs.elim
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hG m)
      ((⟨(z.1.2, z.2), hz'⟩, e) : ((B₀.unionProd W' : SSet.{u}) ⊗ Δ[1]).obj m)).trans ?_
    exact congrArg (k.app m) (Prod.ext (Subtype.ext (eq z)) rfl)

variable [Quasicategory X]

variable (B) in
/-- The deformation of the product with a simplex onto the product with the horn at its last
vertex. -/
noncomputable def lastPush (m : ℕ) :
    ((Δ[m + 1] : SSet.{u}) ⊗ B) ⊗ Δ[1] ⟶ (Δ[m + 1] : SSet.{u}) ⊗ B :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ hornPush (Fin.last (m + 1))) (fst _ _ ≫ snd _ _)

theorem ι₀_lastPush (m : ℕ) : ι₀ ≫ lastPush B m = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [lastPush, Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
    refine Eq.trans ?_ ((congrArg (fst (Δ[m + 1] : SSet.{u}) B ≫ ·)
      (ι₀_hornPush (Fin.last (m + 1)))).trans (Category.comp_id _))
    exact SSet.hom_ext fun _ ↦ rfl
  · exact SSet.hom_ext fun _ ↦ rfl

theorem unionProd_le_preimage_lastPush (m : ℕ) :
    ((Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).unionProd B₀).unionProd
        Λ[1, Fin.last 1] ≤
      ((Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).unionProd B₀).preimage
        (lastPush B m) := by
  rintro l ⟨⟨x, b⟩, t⟩ hz
  rcases hz with ⟨-, ht⟩ | ⟨⟨-, hb⟩ | ⟨hx, -⟩, -⟩
  · exact Or.inr ⟨horn_unionProd_le_preimage_hornPush Fin.last_pos l
      (Or.inl ⟨trivial, ht⟩ : ((x, t) : (Δ[m + 1] ⊗ Δ[1] : SSet.{u}).obj l) ∈ _), trivial⟩
  · exact Or.inl ⟨trivial, hb⟩
  · exact Or.inr ⟨horn_unionProd_le_preimage_hornPush Fin.last_pos l
      (Or.inr ⟨hx, trivial⟩ : ((x, t) : (Δ[m + 1] ⊗ Δ[1] : SSet.{u}).obj l) ∈ _), trivial⟩

variable {m : ℕ}

/-- A simplex of the boundary is in the horn at the last vertex or in the face opposite to it. -/
theorem mem_horn_last_or_exists {l : SimplexCategoryᵒᵖ} {x : (Δ[m + 1] : SSet.{u}).obj l}
    (hx : x ∈ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj l) :
    x ∈ (Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj l ∨
      ∃ y, (stdSimplex.δ (Fin.last (m + 1))).app l y = x := by
  obtain ⟨c, hc⟩ := not_forall.1 hx
  by_cases hc' : c = Fin.last (m + 1)
  · exact Or.inr (exists_δ_last_eq x fun i hi ↦ hc ⟨i, hi.trans hc'.symm⟩)
  · exact Or.inl (mem_horn_of_missing _ c hc' fun i hi ↦ hc ⟨i, hi⟩)

variable {W : SSet.{u}} (W' : W.Subcomplex) (a : W ⟶ X) (σ : Δ[m + 1] ⟶ T)
  (k : (((∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).unionProd B₀).unionProd W' : SSet.{u}) ⊗
    Δ[1] ⟶ X)
  (G₁ : (((Δ[m + 1] : SSet.{u}) ⊗ B) ⊗ W) ⊗ Δ[1] ⟶ X)

variable (B) in
/-- The face opposite to the last vertex. -/
abbrev lastFace (m : ℕ) : (Δ[m] : SSet.{u}) ⊗ B ⟶ (Δ[m + 1] : SSet.{u}) ⊗ B :=
  stdSimplex.δ (Fin.last (m + 1)) ▷ B

/-- The face lies in the boundary. -/
theorem lastFace_mem {l : SimplexCategoryᵒᵖ} (z : (((Δ[m] : SSet.{u}) ⊗ B) ⊗ W).obj l) :
    (lastFace B m ▷ W).app l z ∈
      (((∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).unionProd B₀).unionProd W').obj l :=
  Or.inr ⟨Or.inr ⟨δ_last_mem_boundary z.1.1, trivial⟩, trivial⟩

/-- The part of the face which lies over the horn. -/
theorem lastFace_mem_horn_iff {l : SimplexCategoryᵒᵖ}
    (z : (((Δ[m] : SSet.{u}) ⊗ B) ⊗ W).obj l) :
    (lastFace B m ▷ W).app l z ∈
        (((Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).unionProd
          B₀).unionProd W').obj l ↔
      z ∈ (((∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).unionProd B₀).unionProd W').obj l := by
  constructor <;> rintro (⟨-, hw⟩ | ⟨⟨-, hb⟩ | ⟨hx, -⟩, -⟩)
  exacts [Or.inl ⟨trivial, hw⟩, Or.inr ⟨Or.inl ⟨trivial, hb⟩, trivial⟩,
    Or.inr ⟨Or.inr ⟨(δ_last_mem_horn_iff z.1.1).1 hx, trivial⟩, trivial⟩,
    Or.inl ⟨trivial, hw⟩, Or.inr ⟨Or.inl ⟨trivial, hb⟩, trivial⟩,
    Or.inr ⟨Or.inr ⟨(δ_last_mem_horn_iff z.1.1).2 hx, trivial⟩, trivial⟩]

omit [Quasicategory X] in
/-- On the face opposite to the last vertex the given cocone and the one extended from the horn
are joined by a homotopy. -/
theorem exists_faceHomotopy
    (hm : ExtendsCocones ((∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).unionProd B₀)
      ((stdSimplex.δ (Fin.last (m + 1)) ≫ σ) ▷ B ≫ G))
    (k₀ : ι₀ ≫ k = (Subcomplex.unionProd _ W').ι ≫ fst _ _ ≫ σ ▷ B ≫ G)
    (k₁ : ι₁ ≫ k = (Subcomplex.unionProd _ W').ι ≫ snd _ _ ≫ a)
    (G₁₀ : ι₀ ≫ G₁ = fst _ _ ≫ σ ▷ B ≫ G) (G₁₁ : ι₁ ≫ G₁ = snd _ _ ≫ a)
    (G₁k : ∀ {l} (z : (Subcomplex.unionProd
      ((∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).unionProd B₀) W' : SSet.{u}).obj l)
      (e : (Δ[1] : SSet.{u}).obj l),
      z.1 ∈ (((Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).unionProd
        B₀).unionProd W').obj l → G₁.app l (z.1, e) = k.app l (z, e)) :
    ∃ H : (((Δ[m] : SSet.{u}) ⊗ B) ⊗ (W ⊗ Δ[1])) ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = fst _ _ ≫ lastFace B m ≫ σ ▷ B ≫ G ∧ ι₁ ≫ H = snd _ _ ≫ fst _ _ ≫ a ∧
      (∀ {l} (x : ((Δ[m] : SSet.{u}) ⊗ B).obj l) (w : W.obj l) (s e : (Δ[1] : SSet.{u}).obj l),
        ((x, (w, s)) : (((Δ[m] : SSet.{u}) ⊗ B) ⊗ (W ⊗ Δ[1])).obj l) ∈
          (((∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).unionProd B₀).unionProd
            (W'.unionProd Λ[1, Fin.last 1])).obj l →
          H.app l ((x, (w, s)), e) = G₁.app l ((lastFace B m ▷ W).app l (x, w), e)) ∧
      ∀ {l} (z : (((Δ[m] : SSet.{u}) ⊗ B) ⊗ W).obj l) (e : (Δ[1] : SSet.{u}).obj l),
        H.app l ((z.1, ι₀.app l z.2), e) = k.app l (⟨_, lastFace_mem W' z⟩, e) := by
  let Af : ((Δ[m] : SSet.{u}) ⊗ B).Subcomplex := Subcomplex.unionProd ∂Δ[m] B₀
  let Wf' : (W ⊗ Δ[1]).Subcomplex := W'.unionProd ∂Δ[1]
  let P : SSet.{u} := (((Δ[m] : SSet.{u}) ⊗ B) ⊗ (W ⊗ Δ[1])) ⊗ Δ[1]
  let A₀ : P.Subcomplex := (Af.unionProd (W'.unionProd Λ[1, Fin.last 1])).prod ⊤
  have hA₀ : A₀ ≤ (Af.unionProd Wf').prod ⊤ := by
    refine Subcomplex.prod_monotone (sup_le_sup (Subcomplex.prod_monotone le_rfl ?_) le_rfl) le_rfl
    refine sup_le_sup (Subcomplex.prod_monotone le_rfl fun l e he ↦ ?_) le_rfl
    exact (mem_boundary_one_iff e).2 (Or.inr ((mem_horn_one_iff _ 0 (by decide) e).1 he))
  let Φ : (((Δ[m] : SSet.{u}) ⊗ B) ⊗ W) ⊗ Δ[1] ⟶ P :=
    (((Δ[m] : SSet.{u}) ⊗ B) ◁ ι₀) ▷ Δ[1]
  obtain ⟨kf, kf_A, kf_Φ⟩ := exists_desc_of_cover hA₀ Φ
    (fun l x y hxy ↦ congrArg (fun z : P.obj l ↦
      (((z.1.1, z.1.2.1), z.2) : ((((Δ[m] : SSet.{u}) ⊗ B) ⊗ W) ⊗ Δ[1]).obj l)) hxy)
    (fun l x ↦ ⟨Or.inl ⟨trivial, Or.inl ⟨trivial,
      (mem_boundary_one_iff _).2 (Or.inl fun _ ↦ rfl)⟩⟩, trivial⟩)
    (A₀.ι ≫ (_ ◁ fst W Δ[1]) ▷ Δ[1] ≫ (lastFace B m ▷ W) ▷ Δ[1] ≫ G₁)
    ((Subcomplex.lift (lastFace B m ▷ W) (by
      rintro l - ⟨z, rfl⟩
      exact lastFace_mem W' z) : ((Δ[m] : SSet.{u}) ⊗ B) ⊗ W ⟶ _) ▷ Δ[1] ≫ k)
    (fun l x hx ↦ by
      refine G₁k ⟨_, lastFace_mem W' x.1⟩ x.2 ((lastFace_mem_horn_iff W' x.1).2 ?_)
      rcases hx.1 with ⟨-, ⟨-, h0⟩ | ⟨hw, -⟩⟩ | ⟨hb, -⟩
      · exact absurd ((mem_horn_one_iff _ 0 (by decide) _).1 h0 0)
          (show (0 : Fin 2) ≠ 1 by decide)
      · exact Or.inl ⟨trivial, hw⟩
      · exact Or.inr ⟨hb, trivial⟩)
    (by
      rintro l ⟨⟨x, w, s⟩, e⟩ ⟨⟨-, ⟨-, hs⟩ | ⟨hw, -⟩⟩ | ⟨hb, -⟩, -⟩
      · rcases (mem_boundary_one_iff s).1 hs with h | h
        · refine Or.inr ⟨((x, w), e), Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl⟩
          exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
            (OrderHom.ext _ _ (funext fun i ↦ (h i).symm)))
        · exact Or.inl ⟨Or.inl ⟨trivial, Or.inl ⟨trivial,
            (mem_horn_one_iff _ 0 (by decide) s).2 h⟩⟩, trivial⟩
      · exact Or.inl ⟨Or.inl ⟨trivial, Or.inr ⟨hw, trivial⟩⟩, trivial⟩
      · exact Or.inl ⟨Or.inr ⟨hb, trivial⟩, trivial⟩)
  let kf' : (Af.unionProd Wf' : SSet.{u}) ⊗ Δ[1] ⟶ X := Subcomplex.lift
    ((Af.unionProd Wf').ι ▷ Δ[1]) (by
      rintro l - ⟨z, rfl⟩
      exact ⟨z.1.2, trivial⟩) ≫ kf
  have hkf : ∀ {l} (x : ((Δ[m] : SSet.{u}) ⊗ B).obj l) (w : W.obj l)
      (s e : (Δ[1] : SSet.{u}).obj l) (hz : (((x, (w, s)), e) : P.obj l) ∈ _),
      kf.app l ⟨((x, (w, s)), e), hz⟩ = G₁.app l ((lastFace B m ▷ W).app l (x, w), e) ∨
        kf.app l ⟨((x, (w, s)), e), hz⟩ = k.app l (⟨_, lastFace_mem W' (x, w)⟩, e) := by
    intro l x w s e hz
    by_cases h : (((x, (w, s)), e) : P.obj l) ∈ A₀.obj l
    · exact Or.inl (kf_A l _ h)
    · have hs : ∀ i, stdSimplex.asOrderHom s i = 0 := by
        rcases hz.1 with ⟨-, ⟨-, hs⟩ | ⟨hw, -⟩⟩ | ⟨hb, -⟩
        · refine ((mem_boundary_one_iff s).1 hs).resolve_right fun h' ↦ h ⟨Or.inl ⟨trivial,
            Or.inl ⟨trivial, (mem_horn_one_iff _ 0 (by decide) s).2 h'⟩⟩, trivial⟩
        · exact absurd ⟨Or.inl ⟨trivial, Or.inr ⟨hw, trivial⟩⟩, trivial⟩ h
        · exact absurd ⟨Or.inr ⟨hb, trivial⟩, trivial⟩ h
      obtain rfl : s = (ι₀.app l w).2 := stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hs)))
      exact Or.inr (kf_Φ l ((x, w), e))
  obtain ⟨H, H₀, H₁, Hk⟩ := hm Wf' (fst _ _ ≫ a) kf'
    (SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x, w, s⟩, hz⟩ ↦ by
      rcases hkf x w s _ ⟨hz, trivial⟩ with h | h
      · exact h.trans (ConcreteCategory.congr_hom (NatTrans.congr_app G₁₀ l) _)
      · exact h.trans (ConcreteCategory.congr_hom (NatTrans.congr_app k₀ l) ⟨_, _⟩))
    (SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x, w, s⟩, hz⟩ ↦ by
      rcases hkf x w s _ ⟨hz, trivial⟩ with h | h
      · exact h.trans (ConcreteCategory.congr_hom (NatTrans.congr_app G₁₁ l) _)
      · exact h.trans (ConcreteCategory.congr_hom (NatTrans.congr_app k₁ l) ⟨_, _⟩))
  refine ⟨H, H₀.trans (SSet.hom_ext fun _ ↦ rfl), H₁, fun {l} x w s e hz ↦ ?_, fun {l} z e ↦ ?_⟩
  · have h : (((x, (w, s)), e) : P.obj l) ∈ A₀.obj l := ⟨hz, trivial⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app Hk l)
      ((⟨_, (hA₀ l h).1⟩, e) : ((Af.unionProd Wf' : SSet.{u}) ⊗ Δ[1]).obj l)).trans (kf_A l _ h)
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app Hk l)
      ((⟨_, Or.inl ⟨trivial, Or.inl ⟨trivial, (mem_boundary_one_iff _).2
        (Or.inl fun _ ↦ rfl)⟩⟩⟩, e) : ((Af.unionProd Wf' : SSet.{u}) ⊗ Δ[1]).obj l)).trans
      (kf_Φ l (z, e))

/-- Moving a cocone extended from the horn along the homotopy on the face gives an extension of
the given one. -/
theorem exists_extension_of_faceHomotopy
    (G₁₀ : ι₀ ≫ G₁ = fst _ _ ≫ σ ▷ B ≫ G) (G₁₁ : ι₁ ≫ G₁ = snd _ _ ≫ a)
    (G₁k : ∀ {l} (z : (Subcomplex.unionProd
      ((∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).unionProd B₀) W' : SSet.{u}).obj l)
      (e : (Δ[1] : SSet.{u}).obj l),
      z.1 ∈ (((Λ[m + 1, Fin.last (m + 1)] : (Δ[m + 1] : SSet.{u}).Subcomplex).unionProd
        B₀).unionProd W').obj l → G₁.app l (z.1, e) = k.app l (z, e))
    (H : (((Δ[m] : SSet.{u}) ⊗ B) ⊗ (W ⊗ Δ[1])) ⊗ Δ[1] ⟶ X)
    (H₀ : ι₀ ≫ H = fst _ _ ≫ lastFace B m ≫ σ ▷ B ≫ G)
    (H₁ : ι₁ ≫ H = snd _ _ ≫ fst _ _ ≫ a)
    (HG : ∀ {l} (x : ((Δ[m] : SSet.{u}) ⊗ B).obj l) (w : W.obj l)
      (s e : (Δ[1] : SSet.{u}).obj l),
      ((x, (w, s)) : (((Δ[m] : SSet.{u}) ⊗ B) ⊗ (W ⊗ Δ[1])).obj l) ∈
        (((∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).unionProd B₀).unionProd
          (W'.unionProd Λ[1, Fin.last 1])).obj l →
        H.app l ((x, (w, s)), e) = G₁.app l ((lastFace B m ▷ W).app l (x, w), e))
    (Hk : ∀ {l} (z : (((Δ[m] : SSet.{u}) ⊗ B) ⊗ W).obj l) (e : (Δ[1] : SSet.{u}).obj l),
      H.app l ((z.1, ι₀.app l z.2), e) = k.app l (⟨_, lastFace_mem W' z⟩, e)) :
    ∃ L : (((Δ[m + 1] : SSet.{u}) ⊗ B) ⊗ W) ⊗ Δ[1] ⟶ X,
      ι₀ ≫ L = fst _ _ ≫ σ ▷ B ≫ G ∧ ι₁ ≫ L = snd _ _ ≫ a ∧
        (Subcomplex.unionProd _ W').ι ▷ Δ[1] ≫ L = k := by
  let A : ((Δ[m + 1] : SSet.{u}) ⊗ B).Subcomplex := Subcomplex.unionProd ∂Δ[m + 1] B₀
  let AΛ : ((Δ[m + 1] : SSet.{u}) ⊗ B).Subcomplex :=
    Subcomplex.unionProd Λ[m + 1, Fin.last (m + 1)] B₀
  let B₂ : SSet.{u} := ((Δ[m + 1] : SSet.{u}) ⊗ B) ⊗ Δ[1]
  let A₂ : B₂.Subcomplex := A.unionProd Λ[1, Fin.last 1]
  let P₂ : SSet.{u} := (B₂ ⊗ W) ⊗ Δ[1]
  let K₂ : P₂.Subcomplex := ((AΛ.unionProd Λ[1, Fin.last 1]).unionProd W').prod ⊤
  have hΛ : AΛ ≤ A := sup_le_sup le_rfl (Subcomplex.prod_monotone (horn_last_le_boundary m) le_rfl)
  have hK₂ : K₂ ≤ (A₂.unionProd W').prod ⊤ :=
    Subcomplex.prod_monotone (sup_le_sup le_rfl (Subcomplex.prod_monotone
      (sup_le_sup le_rfl (Subcomplex.prod_monotone hΛ le_rfl)) le_rfl)) le_rfl
  let Φ₂ : (((Δ[m] : SSet.{u}) ⊗ B) ⊗ (W ⊗ Δ[1])) ⊗ Δ[1] ⟶ P₂ :=
    lift (lift (lift (fst _ _ ≫ fst _ _ ≫ lastFace B m)
      (fst _ _ ≫ snd _ _ ≫ snd _ _)) (fst _ _ ≫ snd _ _ ≫ fst _ _)) (snd _ _)
  obtain ⟨k₂, k₂_A, k₂_Φ⟩ := exists_desc_of_cover hK₂ Φ₂
    (fun l ⟨⟨⟨x, b⟩, w, s⟩, e⟩ ⟨⟨⟨x', b'⟩, w', s'⟩, e'⟩ h ↦ by
      have h' : (((((stdSimplex.δ (Fin.last (m + 1))).app l x, b), s), w), e) =
          (((((stdSimplex.δ (Fin.last (m + 1))).app l x', b'), s'), w'), e') := h
      obtain ⟨h₁, rfl⟩ := Prod.mk.inj h'
      obtain ⟨h₂, rfl⟩ := Prod.mk.inj h₁
      obtain ⟨h₃, rfl⟩ := Prod.mk.inj h₂
      obtain ⟨h₄, rfl⟩ := Prod.mk.inj h₃
      rw [δ_app_injective _ l h₄])
    (fun l x ↦ ⟨Or.inr ⟨Or.inr ⟨Or.inr ⟨δ_last_mem_boundary x.1.1.1, trivial⟩, trivial⟩,
      trivial⟩, trivial⟩)
    (K₂.ι ≫ ((fst _ Δ[1]) ▷ W) ▷ Δ[1] ≫ G₁) H
    (fun l ⟨⟨x, w, s⟩, e⟩ hx ↦ by
      refine (HG x w s e ?_).symm
      rcases hx.1 with ⟨-, hw⟩ | ⟨⟨-, hs⟩ | ⟨hb, -⟩, -⟩
      · exact Or.inl ⟨trivial, Or.inr ⟨hw, trivial⟩⟩
      · exact Or.inl ⟨trivial, Or.inl ⟨trivial, hs⟩⟩
      · rcases hb with ⟨-, hb⟩ | ⟨hd, -⟩
        · exact Or.inr ⟨Or.inl ⟨trivial, hb⟩, trivial⟩
        · exact Or.inr ⟨Or.inr ⟨(δ_last_mem_horn_iff x.1).1 hd, trivial⟩, trivial⟩)
    (by
      rintro l ⟨⟨⟨⟨x, b⟩, s⟩, w⟩, e⟩ ⟨⟨-, hw⟩ | ⟨⟨-, hs⟩ | ⟨⟨-, hb⟩ | ⟨hx, -⟩, -⟩, -⟩, -⟩
      · exact Or.inl ⟨Or.inl ⟨trivial, hw⟩, trivial⟩
      · exact Or.inl ⟨Or.inr ⟨Or.inl ⟨trivial, hs⟩, trivial⟩, trivial⟩
      · exact Or.inl ⟨Or.inr ⟨Or.inr ⟨Or.inl ⟨trivial, hb⟩, trivial⟩, trivial⟩, trivial⟩
      · rcases mem_horn_last_or_exists hx with hx' | ⟨y, rfl⟩
        · exact Or.inl ⟨Or.inr ⟨Or.inr ⟨Or.inr ⟨hx', trivial⟩, trivial⟩, trivial⟩, trivial⟩
        · exact Or.inr ⟨(((y, b), (w, s)), e), rfl⟩)
  have hk₂ : ∀ {l} (x : ((Δ[m + 1] : SSet.{u}) ⊗ B).obj l) (s : (Δ[1] : SSet.{u}).obj l)
      (w : W.obj l) (e : (Δ[1] : SSet.{u}).obj l) (hz : ((((x, s), w), e) : P₂.obj l) ∈ _),
      (((((x, s), w), e) : P₂.obj l) ∈ K₂.obj l ∧
          k₂.app l ⟨(((x, s), w), e), hz⟩ = G₁.app l ((x, w), e)) ∨
        ∃ y, (lastFace B m).app l y = x ∧
          k₂.app l ⟨(((x, s), w), e), hz⟩ = H.app l ((y, (w, s)), e) := by
    intro l x s w e hz
    by_cases h : ((((x, s), w), e) : P₂.obj l) ∈ K₂.obj l
    · exact Or.inl ⟨h, k₂_A l _ h⟩
    obtain ⟨x, b⟩ := x
    rcases hz.1 with ⟨-, hw⟩ | ⟨⟨-, hs⟩ | ⟨⟨-, hb⟩ | ⟨hx, -⟩, -⟩, -⟩
    · exact absurd ⟨Or.inl ⟨trivial, hw⟩, trivial⟩ h
    · exact absurd ⟨Or.inr ⟨Or.inl ⟨trivial, hs⟩, trivial⟩, trivial⟩ h
    · exact absurd ⟨Or.inr ⟨Or.inr ⟨Or.inl ⟨trivial, hb⟩, trivial⟩, trivial⟩, trivial⟩ h
    rcases mem_horn_last_or_exists hx with hx' | ⟨y, rfl⟩
    · exact absurd ⟨Or.inr ⟨Or.inr ⟨Or.inr ⟨hx', trivial⟩, trivial⟩, trivial⟩, trivial⟩ h
    · exact Or.inr ⟨(y, b), rfl, k₂_Φ l (((y, b), (w, s)), e)⟩
  let h₂ : B₂ ⊗ Δ[1] ⟶ B₂ :=
    lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ Canon.intervalMax)
  have h₂₀ : ι₀ ≫ h₂ = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (SSet.hom_ext fun _ ↦ rfl) ?_
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    apply stdSimplex.objEquiv.injective
    ext i
    exact congrArg Fin.val (sup_bot_eq (stdSimplex.asOrderHom z.2 i))
  have h₂A : A₂.unionProd Λ[1, Fin.last 1] ≤ A₂.preimage h₂ := by
    rintro l ⟨⟨x, s⟩, t⟩ hz
    rcases hz with ⟨-, ht⟩ | ⟨⟨-, hs⟩ | ⟨hx, -⟩, -⟩
    · refine Or.inl ⟨trivial, (mem_horn_one_iff _ 0 (by decide) _).2 fun i ↦ ?_⟩
      change stdSimplex.asOrderHom s i ⊔ stdSimplex.asOrderHom t i = Fin.last 1
      rw [(mem_horn_one_iff _ 0 (by decide) _).1 ht i]
      exact sup_top_eq _
    · refine Or.inl ⟨trivial, (mem_horn_one_iff _ 0 (by decide) _).2 fun i ↦ ?_⟩
      change stdSimplex.asOrderHom s i ⊔ stdSimplex.asOrderHom t i = Fin.last 1
      rw [(mem_horn_one_iff _ 0 (by decide) _).1 hs i]
      exact top_sup_eq _
    · exact Or.inr ⟨hx, trivial⟩
  obtain ⟨G₂, G₂₀, G₂₁, G₂k⟩ := exists_coconeExtension_of_deformation h₂ A₂ W' h₂₀ h₂A
    (fst _ _ ≫ σ ▷ B ≫ G) a
    (Subcomplex.lift ((A₂.unionProd W').ι ▷ Δ[1]) (by
      rintro l - ⟨z, rfl⟩
      exact ⟨z.1.2, trivial⟩) ≫ k₂)
    (SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨x, s⟩, w⟩, hz⟩ ↦ by
      rcases hk₂ x s w _ ⟨hz, trivial⟩ with ⟨-, h⟩ | ⟨y, rfl, h⟩
      · exact h.trans (ConcreteCategory.congr_hom (NatTrans.congr_app G₁₀ l)
          ((x, w) : (((Δ[m + 1] : SSet.{u}) ⊗ B) ⊗ W).obj l))
      · exact h.trans (ConcreteCategory.congr_hom (NatTrans.congr_app H₀ l)
          ((y, (w, s)) : (((Δ[m] : SSet.{u}) ⊗ B) ⊗ (W ⊗ Δ[1])).obj l)))
    (SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨x, s⟩, w⟩, hz⟩ ↦ by
      rcases hk₂ x s w _ ⟨hz, trivial⟩ with ⟨-, h⟩ | ⟨y, rfl, h⟩
      · exact h.trans (ConcreteCategory.congr_hom (NatTrans.congr_app G₁₁ l)
          ((x, w) : (((Δ[m + 1] : SSet.{u}) ⊗ B) ⊗ W).obj l))
      · exact h.trans (ConcreteCategory.congr_hom (NatTrans.congr_app H₁ l)
          ((y, (w, s)) : (((Δ[m] : SSet.{u}) ⊗ B) ⊗ (W ⊗ Δ[1])).obj l)))
  refine ⟨(ι₀ ▷ W) ▷ Δ[1] ≫ G₂, ?_, ?_, ?_⟩
  · rw [ι₀_comp_assoc, G₂₀]
    exact SSet.hom_ext fun _ ↦ rfl
  · rw [ι₁_comp_assoc, G₂₁]
    exact SSet.hom_ext fun _ ↦ rfl
  · refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨x, w⟩, hz⟩, e⟩ ↦ ?_
    have hx₂ : ((ι₀ ▷ W).app l (x, w)) ∈ (A₂.unionProd W').obj l := by
      rcases hz with ⟨-, hw⟩ | ⟨hx, -⟩
      exacts [Or.inl ⟨trivial, hw⟩, Or.inr ⟨Or.inr ⟨hx, trivial⟩, trivial⟩]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app G₂k l)
      ((⟨_, hx₂⟩, e) : ((A₂.unionProd W' : SSet.{u}) ⊗ Δ[1]).obj l)).trans ?_
    rcases hk₂ x (ι₀.app l x).2 w e ⟨hx₂, trivial⟩ with ⟨hK, h⟩ | ⟨y, rfl, h⟩
    · refine h.trans (G₁k ⟨(x, w), hz⟩ e ?_)
      rcases hK.1 with ⟨-, hw⟩ | ⟨⟨-, hs⟩ | ⟨hb, -⟩, -⟩
      · exact Or.inl ⟨trivial, hw⟩
      · exact absurd ((mem_horn_one_iff _ 0 (by decide) _).1 hs 0)
          (show (0 : Fin 2) ≠ 1 by decide)
      · exact Or.inr ⟨hb, trivial⟩
    · exact h.trans (Hk (y, w) e)


/-- Extension of cocones over the face opposite to the last vertex gives it over the simplex. -/
theorem extendsCocones_succ {m : ℕ} (σ : Δ[m + 1] ⟶ T)
    (hm : ExtendsCocones ((∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).unionProd B₀)
      ((stdSimplex.δ (Fin.last (m + 1)) ≫ σ) ▷ B ≫ G)) :
    ExtendsCocones ((∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).unionProd B₀)
      (σ ▷ B ≫ G) := by
  intro W W' a k k₀ k₁
  let AΛ : ((Δ[m + 1] : SSet.{u}) ⊗ B).Subcomplex :=
    Subcomplex.unionProd Λ[m + 1, Fin.last (m + 1)] B₀
  have hD : AΛ.unionProd W' ≤
      ((∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).unionProd B₀).unionProd W' :=
    sup_le_sup le_rfl (Subcomplex.prod_monotone
      (sup_le_sup le_rfl (Subcomplex.prod_monotone (horn_last_le_boundary m) le_rfl)) le_rfl)
  obtain ⟨G₁, G₁₀, G₁₁, G₁k⟩ := exists_coconeExtension_of_deformation (lastPush B m) AΛ W'
    (ι₀_lastPush m) (unionProd_le_preimage_lastPush m) (σ ▷ B ≫ G) a
    (Subcomplex.homOfLE hD ▷ Δ[1] ≫ k)
    (by rw [ι₀_comp_assoc, k₀]; rfl) (by rw [ι₁_comp_assoc, k₁]; rfl)
  have hG₁k : ∀ {l} (z : (Subcomplex.unionProd
      ((∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).unionProd B₀) W' : SSet.{u}).obj l)
      (e : (Δ[1] : SSet.{u}).obj l), z.1 ∈ (AΛ.unionProd W').obj l →
      G₁.app l (z.1, e) = k.app l (z, e) := fun {l} z e hz ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app G₁k l)
      ((⟨z.1, hz⟩, e) : ((AΛ.unionProd W' : SSet.{u}) ⊗ Δ[1]).obj l)
  obtain ⟨H, H₀, H₁, HG, Hk⟩ :=
    exists_faceHomotopy W' a σ k G₁ hm k₀ k₁ G₁₀ G₁₁ hG₁k
  exact exists_extension_of_faceHomotopy W' a σ k G₁ G₁₀ G₁₁ hG₁k H H₀ H₁ HG Hk

/-- Cocones extend over a simplex if they do at its first vertex. -/
theorem extendsCocones_simplex_of_zero (m : ℕ) (σ : Δ[m] ⟶ T)
    (h : ExtendsCocones B₀
      (lift (const (σ.app _ (stdSimplex.obj₀Equiv.symm 0))) (𝟙 B) ≫ G)) :
    ExtendsCocones ((∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).unionProd B₀) (σ ▷ B ≫ G) := by
  induction m with
  | zero =>
    refine extendsCocones_zero σ ?_
    rwa [show yonedaEquiv σ = σ.app _ (stdSimplex.obj₀Equiv.symm 0) from
      congrArg (σ.app _) (eq_of_stdSimplex_zero _ _)]
  | succ m ih =>
    refine extendsCocones_succ σ (ih _ ?_)
    rwa [show (stdSimplex.δ (Fin.last (m + 1)) ≫ σ).app _ (stdSimplex.obj₀Equiv.symm 0) =
      σ.app _ (stdSimplex.obj₀Equiv.symm 0) from congrArg (σ.app _)
        (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun _ ↦ Fin.succAbove_ne_zero_zero (Fin.last_pos.ne')))))]

/-- Cocones extend over all simplices if they do at all vertices. -/
theorem extendsCocones_simplex
    (h : ∀ t : T _⦋0⦌, ExtendsCocones B₀ (lift (const t) (𝟙 B) ≫ G)) (m : ℕ) (σ : Δ[m] ⟶ T) :
    ExtendsCocones ((∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).unionProd B₀) (σ ▷ B ≫ G) :=
  extendsCocones_simplex_of_zero m σ (h _)

/-- The part of a cylinder on which a cocone extended in a parameter is given. -/
abbrev parameterPart (B₀ : B.Subcomplex) {W : SSet.{u}} (W' : W.Subcomplex) :
    ((B ⊗ W) ⊗ Δ[1]).Subcomplex :=
  (B₀.unionProd W').unionProd ∂Δ[1]

/-- A family of cylinders with the right ends, given on their prescribed parts in the parameter,
extends over each simplex of the parameter. -/
theorem exists_parameterLift
    (h : ∀ t : T _⦋0⦌, ExtendsCocones B₀ (lift (const t) (𝟙 B) ≫ G))
    {W : SSet.{u}} (W' : W.Subcomplex) (a : W ⟶ X)
    (κ : (parameterPart B₀ W' : SSet.{u}) ⊗ T ⟶ X)
    (hκ : ∀ {l} (c : (parameterPart B₀ W' : SSet.{u}).obj l) (t : T.obj l),
      c.1.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj l → κ.app l (c, t) =
        if stdSimplex.asOrderHom c.1.2 0 = 0 then G.app l (t, c.1.1.1) else a.app l c.1.1.2)
    {n : ℕ} (σ : Δ[n] ⟶ T) (U : ((B ⊗ W) ⊗ Δ[1]) ⊗ (∂Δ[n] : SSet.{u}) ⟶ X)
    (hU : (parameterPart B₀ W').ι ▷ (∂Δ[n] : SSet.{u}) ≫ U =
      (parameterPart B₀ W' : SSet.{u}) ◁ ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ σ) ≫ κ) :
    ∃ L : ((B ⊗ W) ⊗ Δ[1]) ⊗ Δ[n] ⟶ X,
      (parameterPart B₀ W').ι ▷ (Δ[n] : SSet.{u}) ≫ L =
          (parameterPart B₀ W' : SSet.{u}) ◁ σ ≫ κ ∧
        ((B ⊗ W) ⊗ Δ[1]) ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ L = U := by
  let An : ((Δ[n] : SSet.{u}) ⊗ B).Subcomplex := Subcomplex.unionProd ∂Δ[n] B₀
  let Pn : SSet.{u} := (((Δ[n] : SSet.{u}) ⊗ B) ⊗ W) ⊗ Δ[1]
  let Kn : Pn.Subcomplex := ((Subcomplex.prod ⊤ B₀).unionProd W').prod ⊤
  let Φ : ((B ⊗ W) ⊗ Δ[1]) ⊗ (∂Δ[n] : SSet.{u}) ⟶ Pn := lift (lift (lift
    (snd _ _ ≫ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) (fst _ _ ≫ fst _ _ ≫ fst _ _))
    (fst _ _ ≫ fst _ _ ≫ snd _ _)) (fst _ _ ≫ snd _ _)
  have hKn : Kn ≤ (An.unionProd W').prod ⊤ := Subcomplex.prod_monotone (sup_le_sup le_rfl
    (Subcomplex.prod_monotone le_sup_left le_rfl)) le_rfl
  let part : (Kn : SSet.{u}) ⟶ (parameterPart B₀ W' : SSet.{u}) :=
    Subcomplex.lift (Kn.ι ≫ (snd _ _ ▷ W) ▷ Δ[1]) (by
      rintro l - ⟨⟨z, hz, -⟩, rfl⟩
      rcases hz with ⟨-, hw⟩ | ⟨⟨-, hb⟩, -⟩
      exacts [Or.inr ⟨Or.inl ⟨trivial, hw⟩, trivial⟩, Or.inr ⟨Or.inr ⟨hb, trivial⟩, trivial⟩])
  obtain ⟨kn, kn_K, kn_Φ⟩ := exists_desc_of_cover hKn Φ
    (fun l ⟨⟨⟨b, w⟩, e⟩, s, hs⟩ ⟨⟨⟨b', w'⟩, e'⟩, s', hs'⟩ h' ↦ by
      have h'' : (((s, b), w), e) = (((s', b'), w'), e') := h'
      obtain ⟨h₁, rfl⟩ := Prod.mk.inj h''
      obtain ⟨h₂, rfl⟩ := Prod.mk.inj h₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
      rfl)
    (fun l x ↦ ⟨Or.inr ⟨Or.inr ⟨x.2.2, trivial⟩, trivial⟩, trivial⟩)
    (lift part (Kn.ι ≫ fst _ _ ≫ fst _ _ ≫ fst _ _ ≫ σ) ≫ κ) U
    (fun l ⟨⟨⟨b, w⟩, e⟩, s⟩ hx ↦ by
      have hc : (((b, w), e) : ((B ⊗ W) ⊗ Δ[1]).obj l) ∈ (parameterPart B₀ W').obj l := by
        rcases hx.1 with ⟨-, hw⟩ | ⟨⟨-, hb⟩, -⟩
        exacts [Or.inr ⟨Or.inl ⟨trivial, hw⟩, trivial⟩, Or.inr ⟨Or.inr ⟨hb, trivial⟩, trivial⟩]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hU l)
        ((⟨_, hc⟩, s) : ((parameterPart B₀ W' : SSet.{u}) ⊗ (∂Δ[n] : SSet.{u})).obj l)).symm)
    (by
      rintro l ⟨⟨⟨s, b⟩, w⟩, e⟩ ⟨⟨-, hw⟩ | ⟨⟨-, hb⟩ | ⟨hs, -⟩, -⟩, -⟩
      · exact Or.inl ⟨Or.inl ⟨trivial, hw⟩, trivial⟩
      · exact Or.inl ⟨Or.inr ⟨⟨trivial, hb⟩, trivial⟩, trivial⟩
      · exact Or.inr ⟨(((b, w), e), ⟨s, hs⟩), rfl⟩)
  have hkn : ∀ {l} (s : (Δ[n] : SSet.{u}).obj l) (b : B.obj l) (w : W.obj l)
      (e : (Δ[1] : SSet.{u}).obj l) (hz : ((((s, b), w), e) : Pn.obj l) ∈ _)
      (he : e ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj l),
      kn.app l ⟨(((s, b), w), e), hz⟩ =
        if stdSimplex.asOrderHom e 0 = 0 then G.app l (σ.app l s, b) else a.app l w := by
    intro l s b w e hz he
    by_cases h' : ((((s, b), w), e) : Pn.obj l) ∈ Kn.obj l
    · exact (kn_K l _ h').trans (hκ _ _ he)
    · have hs : s ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj l := by
        rcases hz.1 with ⟨-, hw⟩ | ⟨⟨-, hb⟩ | ⟨hs, -⟩, -⟩
        exacts [absurd ⟨Or.inl ⟨trivial, hw⟩, trivial⟩ h',
          absurd ⟨Or.inr ⟨⟨trivial, hb⟩, trivial⟩, trivial⟩ h', hs]
      have hc : (((b, w), e) : ((B ⊗ W) ⊗ Δ[1]).obj l) ∈ (parameterPart B₀ W').obj l :=
        Or.inl ⟨trivial, he⟩
      exact (kn_Φ l (((b, w), e), ⟨s, hs⟩)).trans
        ((ConcreteCategory.congr_hom (NatTrans.congr_app hU l) ((⟨_, hc⟩, ⟨s, hs⟩) :
          ((parameterPart B₀ W' : SSet.{u}) ⊗ (∂Δ[n] : SSet.{u})).obj l)).trans
          (hκ ⟨_, hc⟩ (σ.app l s) he))
  obtain ⟨L, L₀, L₁, Lk⟩ := extendsCocones_simplex h n σ W' a
    (Subcomplex.lift ((An.unionProd W').ι ▷ Δ[1]) (by
      rintro l - ⟨z, rfl⟩
      exact ⟨z.1.2, trivial⟩) ≫ kn)
    (SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨s, b⟩, w⟩, hz⟩ ↦
      (hkn s b w _ ⟨hz, trivial⟩ ((mem_boundary_one_iff _).2 (Or.inl fun _ ↦ rfl))).trans
        (if_pos rfl))
    (SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨s, b⟩, w⟩, hz⟩ ↦
      (hkn s b w _ ⟨hz, trivial⟩ ((mem_boundary_one_iff _).2 (Or.inr fun _ ↦ rfl))).trans
        (if_neg (show ¬ (1 : Fin 2) = 0 by decide)))
  refine ⟨lift (lift (lift (snd _ _) (fst _ _ ≫ fst _ _ ≫ fst _ _))
    (fst _ _ ≫ fst _ _ ≫ snd _ _)) (fst _ _ ≫ snd _ _) ≫ L, ?_, ?_⟩
  · refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨⟨b, w⟩, e⟩, hz⟩, s⟩ ↦ ?_
    change L.app l (((s, b), w), e) = κ.app l (⟨((b, w), e), hz⟩, σ.app l s)
    by_cases he : e ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj l
    · refine Eq.trans ?_ (hκ ⟨_, hz⟩ _ he).symm
      rcases (mem_boundary_one_iff e).1 he with h' | h'
      · exact ((app_end_zero L _ h').trans (ConcreteCategory.congr_hom (NatTrans.congr_app L₀ l)
          (((s, b), w) : (((Δ[n] : SSet.{u}) ⊗ B) ⊗ W).obj l))).trans (if_pos (h' 0)).symm
      · refine ((app_end_one L _ h').trans (ConcreteCategory.congr_hom (NatTrans.congr_app L₁ l)
          (((s, b), w) : (((Δ[n] : SSet.{u}) ⊗ B) ⊗ W).obj l))).trans ?_
        exact (if_neg (show ¬ stdSimplex.asOrderHom e 0 = 0 by rw [h' 0]; decide)).symm
    · have hbw : ((((s, b), w), e) : Pn.obj l) ∈ Kn.obj l := by
        rcases hz with ⟨-, he'⟩ | ⟨⟨-, hw⟩ | ⟨hb, -⟩, -⟩
        exacts [absurd he' he, ⟨Or.inl ⟨trivial, hw⟩, trivial⟩,
          ⟨Or.inr ⟨⟨trivial, hb⟩, trivial⟩, trivial⟩]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app Lk l)
        ((⟨_, (hKn l hbw).1⟩, e) : ((An.unionProd W' : SSet.{u}) ⊗ Δ[1]).obj l)).trans
          (kn_K l _ hbw)
  · refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨b, w⟩, e⟩, s, hs⟩ ↦ ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app Lk l)
      ((⟨((s, b), w), Or.inr ⟨Or.inr ⟨hs, trivial⟩, trivial⟩⟩, e) :
        ((An.unionProd W' : SSet.{u}) ⊗ Δ[1]).obj l)).trans (kn_Φ l (((b, w), e), ⟨s, hs⟩))

/-- Such a family extends over the whole parameter. -/
theorem exists_parameterExtension
    (h : ∀ t : T _⦋0⦌, ExtendsCocones B₀ (lift (const t) (𝟙 B) ≫ G))
    {W : SSet.{u}} (W' : W.Subcomplex) (a : W ⟶ X)
    (κ : (parameterPart B₀ W' : SSet.{u}) ⊗ T ⟶ X)
    (hκ : ∀ {l} (c : (parameterPart B₀ W' : SSet.{u}).obj l) (t : T.obj l),
      c.1.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj l → κ.app l (c, t) =
        if stdSimplex.asOrderHom c.1.2 0 = 0 then G.app l (t, c.1.1.1) else a.app l c.1.1.2) :
    ∃ S : ((B ⊗ W) ⊗ Δ[1]) ⊗ T ⟶ X, (parameterPart B₀ W').ι ▷ T ≫ S = κ := by
  let C := parameterPart B₀ W'
  let p₁ := pullback.fst ((MonoidalClosed.pre C.ι).app X) (MonoidalClosed.curry κ)
  let q := pullback.snd ((MonoidalClosed.pre C.ι).app X) (MonoidalClosed.curry κ)
  have hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q := by
    suffices ∀ n, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι q by
      rw [rlp_monomorphisms]
      rintro _ _ _ ⟨n⟩
      exact this n
    intro n
    refine ⟨fun {v σ} sq ↦ ?_⟩
    obtain ⟨L, hL, hL'⟩ := exists_parameterLift h W' a κ hκ σ (MonoidalClosed.uncurry (v ≫ p₁)) (by
      apply MonoidalClosed.curry_injective
      rw [MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_pre_app,
        MonoidalClosed.curry_uncurry, Category.assoc, pullback.condition, ← Category.assoc, sq.w])
    refine ⟨⟨⟨pullback.lift (MonoidalClosed.curry L) σ ?_, pullback.hom_ext ?_ ?_,
      pullback.lift_snd _ _ _⟩⟩⟩
    · rw [MonoidalClosed.curry_pre_app, hL, MonoidalClosed.curry_natural_left]
    · rw [Category.assoc, pullback.lift_fst, ← MonoidalClosed.curry_natural_left, hL',
        MonoidalClosed.curry_uncurry]
    · rw [Category.assoc, pullback.lift_snd, sq.w]
  have := hq (⊥ : T.Subcomplex).ι (inferInstanceAs (Mono _))
  have sq : CommSq (Subcomplex.isInitialBot.to _) (⊥ : T.Subcomplex).ι q (𝟙 T) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  refine ⟨MonoidalClosed.uncurry (sq.lift ≫ p₁), ?_⟩
  apply MonoidalClosed.curry_injective
  rw [← MonoidalClosed.curry_pre_app, MonoidalClosed.curry_uncurry, Category.assoc,
    pullback.condition, ← Category.assoc, sq.fac_right, Category.id_comp]

/-- Cocones extend from `T × B₀` to `T × B` if they extend from `B₀` to `B` at every vertex
of `T`. -/
theorem extendsCocones_top_prod
    (h : ∀ t : T _⦋0⦌, ExtendsCocones B₀ (lift (const t) (𝟙 B) ≫ G)) :
    ExtendsCocones ((⊤ : T.Subcomplex).prod B₀) G := by
  intro W W' a k k₀ k₁
  let D : ((T ⊗ B) ⊗ W).Subcomplex := ((⊤ : T.Subcomplex).prod B₀).unionProd W'
  let C := parameterPart B₀ W'
  let sh : (C : SSet.{u}) ⊗ T ⟶ ((T ⊗ B) ⊗ W) ⊗ Δ[1] := lift (lift (lift (snd _ _)
    (fst _ _ ≫ C.ι ≫ fst _ _ ≫ fst _ _)) (fst _ _ ≫ C.ι ≫ fst _ _ ≫ snd _ _))
    (fst _ _ ≫ C.ι ≫ snd _ _)
  have hC := Subcomplex.unionProd.isPushout D (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let f := hC.desc (coconeEnds G a) k (coconeEnds_compat D G a k k₀ k₁)
  have fk : ∀ {m} (z : (D : SSet.{u}).obj m) (e : (Δ[1] : SSet.{u}).obj m) (hz),
      f.app m ⟨(z.1, e), hz⟩ = k.app m (z, e) := fun {m} z e _ ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (hC.inr_desc _ _ _) m)
      ((z, e) : ((D : SSet.{u}) ⊗ Δ[1]).obj m)
  have fe : ∀ {m} (p : (((T ⊗ B) ⊗ W) ⊗ Δ[1]).obj m) (hp)
      (he : p.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m), f.app m ⟨p, hp⟩ =
        if stdSimplex.asOrderHom p.2 0 = 0 then G.app m p.1.1 else a.app m p.1.2 :=
    fun {m} p _ he ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (hC.inl_desc _ _ _) m)
      ((p.1, ⟨p.2, he⟩) : (((T ⊗ B) ⊗ W) ⊗ (∂Δ[1] : SSet.{u})).obj m)
  let κ : (C : SSet.{u}) ⊗ T ⟶ X := Subcomplex.lift sh (show _ ≤ D.unionProd ∂Δ[1] by
    rintro m - ⟨⟨⟨⟨⟨b, w⟩, e⟩, hz⟩, t⟩, rfl⟩
    rcases hz with ⟨-, he⟩ | ⟨⟨-, hw⟩ | ⟨hb, -⟩, -⟩
    exacts [Or.inl ⟨trivial, he⟩, Or.inr ⟨Or.inl ⟨trivial, hw⟩, trivial⟩,
      Or.inr ⟨Or.inr ⟨⟨trivial, hb⟩, trivial⟩, trivial⟩]) ≫ f
  obtain ⟨S, hS⟩ := exists_parameterExtension h W' a κ fun c t he ↦ fe _ _ he
  let S' : ((T ⊗ B) ⊗ W) ⊗ Δ[1] ⟶ X :=
    lift ((snd T B ▷ W) ▷ Δ[1]) (fst _ _ ≫ fst _ _ ≫ fst _ _) ≫ S
  have hS' : ∀ {m} (p : (((T ⊗ B) ⊗ W) ⊗ Δ[1]).obj m) (hp : p ∈ (D.unionProd ∂Δ[1]).obj m),
      S'.app m p = f.app m ⟨p, hp⟩ := by
    intro m p hp
    obtain ⟨⟨⟨t, b⟩, w⟩, e⟩ := p
    have hc : (((b, w), e) : ((B ⊗ W) ⊗ Δ[1]).obj m) ∈ C.obj m := by
      rcases hp with ⟨-, he⟩ | ⟨⟨-, hw⟩ | ⟨⟨-, hb⟩, -⟩, -⟩
      exacts [Or.inl ⟨trivial, he⟩, Or.inr ⟨Or.inl ⟨trivial, hw⟩, trivial⟩,
        Or.inr ⟨Or.inr ⟨hb, trivial⟩, trivial⟩]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hS m)
      ((⟨_, hc⟩, t) : ((C : SSet.{u}) ⊗ T).obj m)
  refine ⟨S', ?_, ?_, ?_⟩
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    have he := (mem_boundary_one_iff (ι₀.app m z).2).2 (Or.inl fun _ ↦ rfl)
    exact (hS' _ (Or.inl ⟨trivial, he⟩)).trans ((fe _ _ he).trans (if_pos rfl))
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    have he := (mem_boundary_one_iff (ι₁.app m z).2).2 (Or.inr fun _ ↦ rfl)
    exact (hS' _ (Or.inl ⟨trivial, he⟩)).trans
      ((fe _ _ he).trans (if_neg (show ¬ (1 : Fin 2) = 0 by decide)))
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, e⟩ ↦ ?_
    exact (hS' (z.1, e) (Or.inr ⟨z.2, trivial⟩)).trans (fk z e _)

end SSet
