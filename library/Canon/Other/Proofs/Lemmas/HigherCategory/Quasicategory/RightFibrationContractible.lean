import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.RightFibration

/-!
# Right fibrations with contractible fibres

A right fibration whose fibres are contractible is a trivial fibration. Simplices are lifted by
induction on the dimension: a lift is first chosen on the horn at the last vertex, and then moved
along a homotopy, built by induction on the face opposite to that vertex, to the prescribed
boundary. A trivial fibration has a right anodyne section.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

/-- A map defined on a subcomplex extends to a larger one which is covered by it and an injective
map, given compatible values on the latter. -/
theorem exists_desc_of_cover {P Q E : SSet.{u}} {K A : P.Subcomplex} (hA : A ≤ K) (Φ : Q ⟶ P)
    (hinj : ∀ m, Function.Injective (Φ.app m)) (hΦ : ∀ m q, Φ.app m q ∈ K.obj m)
    (f : (A : SSet.{u}) ⟶ E) (g : Q ⟶ E)
    (agree : ∀ m q (h : Φ.app m q ∈ A.obj m), f.app m ⟨Φ.app m q, h⟩ = g.app m q)
    (cover : ∀ m, ∀ z ∈ K.obj m, z ∈ A.obj m ∨ ∃ q, Φ.app m q = z) :
    ∃ h : (K : SSet.{u}) ⟶ E,
      (∀ m z (hz : z ∈ A.obj m), h.app m ⟨z, hA m hz⟩ = f.app m ⟨z, hz⟩) ∧
        ∀ m q, h.app m ⟨Φ.app m q, hΦ m q⟩ = g.app m q := by
  classical
  let c : ∀ m (z : K.obj m), z.1 ∉ A.obj m → Q.obj m := fun m z hz ↦
    ((cover m z.1 z.2).resolve_left hz).choose
  have hc : ∀ m (z : K.obj m) (hz : z.1 ∉ A.obj m), Φ.app m (c m z hz) = z.1 := fun m z hz ↦
    ((cover m z.1 z.2).resolve_left hz).choose_spec
  let h : (K : SSet.{u}) ⟶ E :=
    { app := fun m ↦ ↾fun z ↦ if hz : z.1 ∈ A.obj m then f.app m ⟨z.1, hz⟩
        else g.app m (c m z hz)
      naturality := fun m m' a ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, hz'⟩ ↦ by
        change (if hz : P.map a z ∈ A.obj m' then f.app m' ⟨_, hz⟩
            else g.app m' (c m' ⟨P.map a z, K.map a hz'⟩ hz)) =
          E.map a (if hz : z ∈ A.obj m then f.app m ⟨_, hz⟩ else g.app m (c m ⟨z, hz'⟩ hz))
        by_cases hz : z ∈ A.obj m
        · rw [dif_pos hz, dif_pos (show P.map a z ∈ A.obj m' from A.map a hz)]
          exact NatTrans.naturality_apply f a ⟨z, hz⟩
        · rw [dif_neg hz]
          have e : Φ.app m' (Q.map a (c m ⟨z, hz'⟩ hz)) = P.map a z :=
            (NatTrans.naturality_apply Φ a _).trans (congrArg (P.map a) (hc m ⟨z, hz'⟩ hz))
          by_cases ha : P.map a z ∈ A.obj m'
          · rw [dif_pos ha, ← NatTrans.naturality_apply g, ← agree m' _ (e ▸ ha)]
            exact congrArg (f.app m') (Subtype.ext e.symm)
          · rw [dif_neg ha, ← NatTrans.naturality_apply g]
            exact congrArg (g.app m') (hinj m' ((hc m' _ ha).trans e.symm)) }
  refine ⟨h, fun m z hz ↦ dif_pos hz, fun m q ↦ ?_⟩
  change dite _ _ _ = _
  by_cases hq : Φ.app m q ∈ A.obj m
  · rw [dif_pos hq]
    exact agree m q hq
  · rw [dif_neg hq]
    exact congrArg (g.app m) (hinj m (hc m _ hq))

variable {E B : SSet.{u}} (q : E ⟶ B)

/-- The point has one simplex in each degree. -/
theorem eq_of_stdSimplex_zero {m : SimplexCategoryᵒᵖ} (x y : (Δ[0] : SSet.{u}).obj m) : x = y :=
  stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The fibre of a map over a vertex. -/
def vertexFibre (σ : (Δ[0] : SSet.{u}) ⟶ B) : E.Subcomplex :=
  (Subcomplex.range σ).preimage q

/-- Lifts along `q` of maps on the boundary of the product of a simplex with any pair, over maps
depending on the simplex alone. -/
def LiftsOverSimplex (n : ℕ) : Prop :=
  ∀ {W : SSet.{u}} (A : W.Subcomplex) (σ : (Δ[n] : SSet.{u}) ⟶ B)
    (a : (((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).unionProd A) : SSet.{u}) ⟶ E),
    a ≫ q = ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).unionProd A).ι ≫ fst _ _ ≫ σ →
    ∃ b : (Δ[n] : SSet.{u}) ⊗ W ⟶ E,
      ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).unionProd A).ι ≫ b = a ∧ b ≫ q = fst _ _ ≫ σ

variable {q}

/-- The fibres of a right fibration are Kan complexes. -/
theorem kanComplex_vertexFibre (hq : IsRightFibration_o q) (σ : (Δ[0] : SSet.{u}) ⟶ B) :
    KanComplex (vertexFibre q σ : SSet.{u}) := by
  refine kanComplex_of_isRightFibration fun n i hi ↦ ⟨fun {f g} _ ↦ ?_⟩
  have sq : CommSq (f ≫ (vertexFibre q σ).ι) Λ[n + 1, i].ι q (toPt_o _ ≫ σ) := by
    refine ⟨SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_⟩
    obtain ⟨y, hy⟩ := (f.app m x).2
    exact hy.symm.trans (congrArg (σ.app m) (eq_of_stdSimplex_zero _ _))
  have := hq n i hi
  exact ⟨⟨⟨Subcomplex.lift sq.lift (by
    rintro m - ⟨x, rfl⟩
    exact ⟨(toPt_o _).app m x,
      (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right m) x).symm⟩),
    (cancel_mono (vertexFibre q σ).ι).1 (by rw [Category.assoc]; exact sq.fac_left),
    stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩

/-- Contractible fibres give lifts over vertices. -/
theorem liftsOverSimplex_zero (hq : IsRightFibration_o q)
    (hF : ∀ σ : (Δ[0] : SSet.{u}) ⟶ B,
      Canon.IsWeakEquivalence (terminal.from (vertexFibre q σ : SSet.{u}))) :
    LiftsOverSimplex q 0 := by
  intro W A σ a ha
  let C := (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).unionProd A
  let F := vertexFibre q σ
  have : KanComplex (F : SSet.{u}) := kanComplex_vertexFibre hq σ
  let j : (A : SSet.{u}) ⟶ (C : SSet.{u}) :=
    Subcomplex.lift (A.ι ≫ lift (toPt_o W) (𝟙 W)) (by
      rintro m - ⟨x, rfl⟩
      exact Or.inl ⟨trivial, x.2⟩)
  let f : (A : SSet.{u}) ⟶ (F : SSet.{u}) := Subcomplex.lift (j ≫ a) (by
    rintro m - ⟨x, rfl⟩
    exact ⟨_, (ConcreteCategory.congr_hom (NatTrans.congr_app ha m) (j.app m x)).symm⟩)
  have : KanComplex (⊤_ SSet.{u}) :=
    KanComplex.iff.2 fun _ _ _ _ ↦ ⟨terminal.from _, fun _ _ ↦ terminal.hom_ext _ _⟩
  have hF' := (hF σ).rlp_of_fibration A.ι (inferInstanceAs (Mono A.ι))
  have sq : CommSq f A.ι (terminal.from (F : SSet.{u})) (terminal.from W) :=
    ⟨terminal.hom_ext _ _⟩
  refine ⟨snd _ W ≫ sq.lift ≫ F.ι, SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ ?_,
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_⟩
  · rintro ⟨⟨s, w⟩, hz⟩
    rcases hz with ⟨-, hw⟩ | ⟨hs, -⟩
    · refine (congrArg Subtype.val (ConcreteCategory.congr_hom
        (NatTrans.congr_app sq.fac_left m) ⟨w, hw⟩)).trans ?_
      exact congrArg (a.app m) (Subtype.ext (Prod.ext (eq_of_stdSimplex_zero _ _) rfl))
    · rw [boundary_zero] at hs
      exact hs.elim
  · obtain ⟨y, hy⟩ := (sq.lift.app m x.2).2
    exact hy.symm.trans (congrArg (σ.app m) (eq_of_stdSimplex_zero _ _))

/-- A simplex avoiding the last vertex lies in the face opposite to it. -/
theorem exists_δ_last_eq {n : ℕ} {m : SimplexCategoryᵒᵖ} (x : (Δ[n + 1] : SSet.{u}).obj m)
    (hx : ∀ k, stdSimplex.asOrderHom x k ≠ Fin.last (n + 1)) :
    ∃ s, (stdSimplex.δ (Fin.last (n + 1))).app m s = x := by
  refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun k ↦ (stdSimplex.asOrderHom x k).castPred (hx k),
      fun a b hab ↦ (stdSimplex.asOrderHom x).monotone hab⟩), ?_⟩
  apply stdSimplex.objEquiv.injective
  ext k
  change ((Fin.last (n + 1)).succAbove ((stdSimplex.asOrderHom x k).castPred (hx k))).val = _
  rw [Fin.succAbove_last]
  rfl

/-- Coface maps of standard simplices are injective in every degree. -/
theorem δ_app_injective {n : ℕ} (i : Fin (n + 2)) (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((stdSimplex.δ i : (Δ[n] : SSet.{u}) ⟶ Δ[n + 1]).app m) := by
  intro x y h
  apply stdSimplex.objEquiv.injective
  exact (cancel_mono (SimplexCategory.δ i)).1 (stdSimplex.objEquiv.symm.injective h)

/-- The face opposite to the last vertex of a simplex keeps the positions of vertices. -/
theorem asOrderHom_δ_last {n : ℕ} {m : SimplexCategoryᵒᵖ} (s : (Δ[n] : SSet.{u}).obj m)
    (k : Fin (m.unop.len + 1)) :
    stdSimplex.asOrderHom ((stdSimplex.δ (Fin.last (n + 1))).app m s) k =
      (stdSimplex.asOrderHom s k).castSucc := by
  change Fin.succAbove (Fin.last (n + 1)) (stdSimplex.asOrderHom s k) = _
  rw [Fin.succAbove_last]

/-- The face opposite to the last vertex lies in the boundary. -/
theorem δ_last_mem_boundary {n : ℕ} {m : SimplexCategoryᵒᵖ} (s : (Δ[n] : SSet.{u}).obj m) :
    (stdSimplex.δ (Fin.last (n + 1))).app m s ∈
      (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj m := fun hs ↦ by
  obtain ⟨k, hk⟩ := hs (Fin.last (n + 1))
  rw [asOrderHom_δ_last] at hk
  exact Fin.castSucc_ne_last _ hk

/-- The face opposite to the last vertex meets the horn there in its boundary. -/
theorem δ_last_mem_horn_iff {n : ℕ} {m : SimplexCategoryᵒᵖ} (s : (Δ[n] : SSet.{u}).obj m) :
    (stdSimplex.δ (Fin.last (n + 1))).app m s ∈
      (Λ[n + 1, Fin.last (n + 1)] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj m ↔
      s ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj m := by
  refine ⟨fun h hs ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨c, hc, hc'⟩ := exists_missing_of_mem_horn h
    obtain ⟨c', rfl⟩ := Fin.exists_castSucc_eq.2 hc
    obtain ⟨k, hk⟩ := hs c'
    exact hc' k (by rw [asOrderHom_δ_last, ← hk])
  · obtain ⟨c, hc⟩ := not_forall.1 h
    refine mem_horn_of_missing _ c.castSucc (Fin.castSucc_ne_last _) fun k hk ↦ hc ⟨k, ?_⟩
    rw [asOrderHom_δ_last] at hk
    exact Fin.castSucc_injective _ hk

/-- The horn at the last vertex lies in the boundary. -/
theorem horn_last_le_boundary (n : ℕ) :
    (Λ[n + 1, Fin.last (n + 1)] : (Δ[n + 1] : SSet.{u}).Subcomplex) ≤ ∂Δ[n + 1] := by
  intro m v hv hv'
  obtain ⟨c, -, hc⟩ := exists_missing_of_mem_horn hv
  obtain ⟨k, hk⟩ := hv' c
  exact hc k hk

/-- The horns of the interval and its endpoints. -/
theorem mem_horn_one_iff {m : SimplexCategoryᵒᵖ} (i j : Fin 2) (hij : j ≠ i)
    (e : (Δ[1] : SSet.{u}).obj m) :
    e ∈ (Λ[1, i] : (Δ[1] : SSet.{u}).Subcomplex).obj m ↔
      ∀ k, stdSimplex.asOrderHom e k = i := by
  refine ⟨fun he k ↦ ?_, fun h ↦ mem_horn_of_missing (n := 0) e j hij fun k hk ↦ hij
    (hk.symm.trans (h k))⟩
  obtain ⟨c, hc, h⟩ := exists_missing_of_mem_horn (n := 0) he
  have := h k
  omega

/-- The boundary of the interval consists of its endpoints. -/
theorem mem_boundary_one_iff {m : SimplexCategoryᵒᵖ} (e : (Δ[1] : SSet.{u}).obj m) :
    e ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m ↔
      (∀ k, stdSimplex.asOrderHom e k = 0) ∨ ∀ k, stdSimplex.asOrderHom e k = 1 := by
  refine ⟨fun he ↦ ?_, fun he he' ↦ ?_⟩
  · obtain ⟨c, hc⟩ := not_forall.1 he
    fin_cases c
    · exact Or.inr fun k ↦ Fin.eq_one_of_ne_zero _ fun h ↦ hc ⟨k, h⟩
    · exact Or.inl fun k ↦ by_contra fun h ↦ hc ⟨k, Fin.eq_one_of_ne_zero _ h⟩
  · rcases he with he | he
    · obtain ⟨k, hk⟩ := he' 1
      exact absurd ((he k).symm.trans hk) (by decide)
    · obtain ⟨k, hk⟩ := he' 0
      exact absurd ((he k).symm.trans hk) (by decide)

/-- A map on a subcomplex is the time `0` of a map on the cylinder which is constant over the
smaller subcomplex `D` and given at time `1`. -/
theorem exists_cylinderEnds {P : SSet.{u}} {C D : P.Subcomplex} (hDC : D ≤ C)
    (a : (C : SSet.{u}) ⟶ E) (x : P ⟶ E) (π : P ⟶ B) (ha : a ≫ q = C.ι ≫ π) (hx : x ≫ q = π)
    (hax : Subcomplex.homOfLE hDC ≫ a = D.ι ≫ x) :
    ∃ h : (((D.prod ⊤ ⊔ C.prod (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex)) ⊔
        Subcomplex.range (ι₁ : P ⟶ P ⊗ Δ[1]) : (P ⊗ Δ[1]).Subcomplex) : SSet.{u}) ⟶ E,
      (∀ m p (hp : p ∈ C.obj m) (hz : (ι₀ : P ⟶ P ⊗ Δ[1]).app m p ∈ _),
        h.app m ⟨(ι₀ : P ⟶ P ⊗ Δ[1]).app m p, hz⟩ = a.app m ⟨p, hp⟩) ∧
      ∀ m z (hz : z ∈ _), q.app m (h.app m ⟨z, hz⟩) = π.app m z.1 := by
  let A₀ : (P ⊗ Δ[1]).Subcomplex :=
    D.prod ⊤ ⊔ C.prod (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex)
  have A₀_le : A₀ ≤ C.prod ⊤ := sup_le (Subcomplex.prod_monotone hDC le_rfl)
    (Subcomplex.prod_monotone le_rfl le_top)
  let f₀ : (A₀ : SSet.{u}) ⟶ (C : SSet.{u}) := Subcomplex.lift (A₀.ι ≫ fst P Δ[1]) (by
    rintro m - ⟨z, rfl⟩
    exact (A₀_le m z.2).1)
  obtain ⟨h, hA, hι⟩ := exists_desc_of_cover (K := A₀ ⊔ Subcomplex.range (ι₁ : P ⟶ P ⊗ Δ[1]))
    le_sup_left ι₁ (fun m p p' e ↦ congrArg Prod.fst e) (fun m p ↦ Or.inr ⟨p, rfl⟩) (f₀ ≫ a) x
    (fun m p hp ↦ by
      rcases hp with hp | hp
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app hax m) ⟨p, hp.1⟩
      · exact absurd ((mem_horn_one_iff 0 1 (by decide) _).1 hp.2 0)
          (show (1 : Fin 2) ≠ 0 by decide))
    fun m z hz ↦ hz
  refine ⟨h, fun m p hp hz ↦ ?_, ?_⟩
  · have h0 : (ι₀ : P ⟶ P ⊗ Δ[1]).app m p ∈ A₀.obj m :=
      Or.inr ⟨hp, (mem_horn_one_iff 0 1 (by decide) _).2 fun _ ↦ rfl⟩
    exact hA m _ h0
  · rintro m z (hz | ⟨p, rfl⟩)
    · exact (congrArg (q.app m) (hA m z hz)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app ha m) ⟨z.1, (A₀_le m hz).1⟩)
    · exact (congrArg (q.app m) (hι m p)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hx m) p)

section Prism

variable (n : ℕ) {W : SSet.{u}} (A : W.Subcomplex)

/-- In the cylinder on the product of a simplex with a pair, the part on which a homotopy is
prescribed: the horn at the last vertex at all times, the boundary at time `0`, and everything at
time `1`. -/
noncomputable def prismEnds : (((Δ[n + 1] : SSet.{u}) ⊗ W) ⊗ Δ[1]).Subcomplex :=
  ((Subcomplex.unionProd (Λ[n + 1, Fin.last (n + 1)] : (Δ[n + 1] : SSet.{u}).Subcomplex) A).prod ⊤ ⊔
      (Subcomplex.unionProd (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) A).prod
        (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex)) ⊔
    Subcomplex.range ι₁

/-- The prism on the face opposite to the last vertex. -/
noncomputable def facePrism (W : SSet.{u}) :
    (Δ[n] : SSet.{u}) ⊗ (W ⊗ Δ[1]) ⟶ ((Δ[n + 1] : SSet.{u}) ⊗ W) ⊗ Δ[1] :=
  (α_ _ _ _).inv ≫ (stdSimplex.δ (Fin.last (n + 1)) ▷ W) ▷ Δ[1]

variable {n} {A}

/-- The prism on the last face in coordinates. -/
theorem facePrism_app {m : SimplexCategoryᵒᵖ} (z : ((Δ[n] : SSet.{u}) ⊗ (W ⊗ Δ[1])).obj m) :
    (facePrism n W).app m z = (((stdSimplex.δ (Fin.last (n + 1))).app m z.1, z.2.1), z.2.2) :=
  rfl

/-- The prism on the last face is injective. -/
theorem facePrism_injective (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((facePrism n W).app m) := by
  rintro ⟨s, w, e⟩ ⟨s', w', e'⟩ hz
  have hz' : (((stdSimplex.δ (Fin.last (n + 1))).app m s, w), e) =
      (((stdSimplex.δ (Fin.last (n + 1))).app m s', w'), e') := hz
  obtain ⟨hz₁, hz₂⟩ := Prod.mk.inj hz'
  obtain ⟨hz₃, hz₄⟩ := Prod.mk.inj hz₁
  exact Prod.ext (δ_app_injective _ m hz₃) (Prod.ext hz₄ hz₂)

/-- The simplices of the cylinder over the endpoint `1`. -/
theorem mem_range_ι₁_iff {P : SSet.{u}} {m : SimplexCategoryᵒᵖ}
    (z : (P ⊗ Δ[1] : SSet.{u}).obj m) :
    z ∈ (Subcomplex.range (ι₁ : P ⟶ P ⊗ Δ[1])).obj m ↔
      ∀ k, stdSimplex.asOrderHom z.2 k = 1 := by
  refine ⟨fun ⟨p, hp⟩ k ↦ hp ▸ rfl, fun h ↦ ⟨z.1, Prod.ext rfl ?_⟩⟩
  apply stdSimplex.objEquiv.injective
  ext k
  exact congrArg Fin.val (h k).symm

/-- The prism on the last face meets the prescribed part in its boundary. -/
theorem facePrism_mem_prismEnds_iff {m : SimplexCategoryᵒᵖ}
    (z : ((Δ[n] : SSet.{u}) ⊗ (W ⊗ Δ[1])).obj m) :
    (facePrism n W).app m z ∈ (prismEnds n A).obj m ↔
      z ∈ ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).unionProd
        (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex))).obj m := by
  obtain ⟨s, w, e⟩ := z
  change (((stdSimplex.δ (Fin.last (n + 1))).app m s, w), e) ∈ (prismEnds n A).obj m ↔ _
  constructor
  · rintro ((⟨hz, -⟩ | ⟨-, he⟩) | hz)
    · rcases hz with ⟨-, hw⟩ | ⟨hs, -⟩
      · exact Or.inl ⟨trivial, Or.inr ⟨hw, trivial⟩⟩
      · exact Or.inr ⟨(δ_last_mem_horn_iff s).1 hs, trivial⟩
    · exact Or.inl ⟨trivial, Or.inl ⟨trivial,
        (mem_boundary_one_iff e).2 (Or.inl ((mem_horn_one_iff 0 1 (by decide) e).1 he))⟩⟩
    · exact Or.inl ⟨trivial, Or.inl ⟨trivial,
        (mem_boundary_one_iff e).2 (Or.inr ((mem_range_ι₁_iff _).1 hz))⟩⟩
  · rintro (⟨-, ⟨-, he⟩ | ⟨hw, -⟩⟩ | ⟨hs, -⟩)
    · rcases (mem_boundary_one_iff e).1 he with he | he
      · exact Or.inl (Or.inr ⟨Or.inr ⟨δ_last_mem_boundary s, trivial⟩,
          (mem_horn_one_iff 0 1 (by decide) e).2 he⟩)
      · exact Or.inr ((mem_range_ι₁_iff _).2 he)
    · exact Or.inl (Or.inl ⟨Or.inl ⟨trivial, hw⟩, trivial⟩)
    · exact Or.inl (Or.inl ⟨Or.inr ⟨(δ_last_mem_horn_iff s).2 hs, trivial⟩, trivial⟩)

/-- The cylinder on the boundary together with time `1` is covered by the prescribed part and the
prism on the last face. -/
theorem mem_prismEnds_or_exists {m : SimplexCategoryᵒᵖ}
    (z : (((Δ[n + 1] : SSet.{u}) ⊗ W) ⊗ Δ[1]).obj m)
    (hz : z ∈ (((∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).unionProd A).unionProd
      (Λ[1, Fin.last 1] : (Δ[1] : SSet.{u}).Subcomplex)).obj m) :
    z ∈ (prismEnds n A).obj m ∨ ∃ y, (facePrism n W).app m y = z := by
  obtain ⟨⟨v, w⟩, e⟩ := z
  rcases hz with ⟨-, he⟩ | ⟨⟨-, hw⟩ | ⟨hv, -⟩, -⟩
  · exact Or.inl (Or.inr ((mem_range_ι₁_iff _).2
      ((mem_horn_one_iff (Fin.last 1) 0 (by decide) e).1 he)))
  · exact Or.inl (Or.inl (Or.inl ⟨Or.inl ⟨trivial, hw⟩, trivial⟩))
  · by_cases hv' : v ∈ (Λ[n + 1, Fin.last (n + 1)] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj m
    · exact Or.inl (Or.inl (Or.inl ⟨Or.inr ⟨hv', trivial⟩, trivial⟩))
    · obtain ⟨c, hc⟩ := not_forall.1 hv
      obtain ⟨s, rfl⟩ := exists_δ_last_eq v fun k hk ↦ by
        rcases eq_or_ne c (Fin.last (n + 1)) with rfl | hcl
        · exact hc ⟨k, hk⟩
        · exact hv' (mem_horn_of_missing _ c hcl fun k' hk' ↦ hc ⟨k', hk'⟩)
      exact Or.inr ⟨(s, w, e), rfl⟩

/-- The homotopy on the prism of the last face, built from lifts for that face. -/
theorem LiftsOverSimplex.exists_prism (hn : LiftsOverSimplex q n)
    (σ : (Δ[n + 1] : SSet.{u}) ⟶ B) (h₀ : (prismEnds n A : SSet.{u}) ⟶ E)
    (h₀q : ∀ m z (hz : z ∈ (prismEnds n A).obj m), q.app m (h₀.app m ⟨z, hz⟩) = σ.app m z.1.1) :
    ∃ G : (Δ[n] : SSet.{u}) ⊗ (W ⊗ Δ[1]) ⟶ E,
      (∀ m z (hz : (facePrism n W).app m z ∈ (prismEnds n A).obj m),
        h₀.app m ⟨_, hz⟩ = G.app m z) ∧
      ∀ m z, q.app m (G.app m z) = σ.app m ((facePrism n W).app m z).1.1 := by
  let C := (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).unionProd
    (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex))
  let f₁ : (C : SSet.{u}) ⟶ (prismEnds n A : SSet.{u}) :=
    Subcomplex.lift (C.ι ≫ facePrism n W) (by
      rintro m - ⟨z, rfl⟩
      exact (facePrism_mem_prismEnds_iff z.1).2 z.2)
  have hf₁ : ∀ m (z : ((Δ[n] : SSet.{u}) ⊗ (W ⊗ Δ[1])).obj m) (hz : z ∈ C.obj m),
      f₁.app m ⟨z, hz⟩ =
        ⟨(facePrism n W).app m z, (facePrism_mem_prismEnds_iff z).2 hz⟩ :=
    fun _ _ _ ↦ rfl
  obtain ⟨G, hG, hGq⟩ := hn _ (stdSimplex.δ (Fin.last (n + 1)) ≫ σ) (f₁ ≫ h₀)
    (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, hz⟩ ↦ by
      have := h₀q m _ ((facePrism_mem_prismEnds_iff z).2 hz)
      simp only [facePrism_app] at this
      simpa [hf₁, facePrism_app] using! this)
  refine ⟨G, fun m z hz ↦ ?_, fun m z ↦ ?_⟩
  · have := ConcreteCategory.congr_hom (NatTrans.congr_app hG m)
      ⟨z, (facePrism_mem_prismEnds_iff z).1 hz⟩
    exact ((congrArg (h₀.app m) (hf₁ m z _)).symm.trans this.symm)
  · rw [facePrism_app]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hGq m) z

/-- The part on which the homotopy is prescribed lies over the boundary or at time `1`. -/
theorem prismEnds_le : prismEnds n A ≤
    ((∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).unionProd A).unionProd
      (Λ[1, Fin.last 1] : (Δ[1] : SSet.{u}).Subcomplex) := by
  refine sup_le (sup_le ?_ ?_) ?_
  · rintro m z ⟨⟨-, hw⟩ | ⟨hs, -⟩, -⟩
    · exact Or.inr ⟨Or.inl ⟨trivial, hw⟩, trivial⟩
    · exact Or.inr ⟨Or.inr ⟨horn_last_le_boundary n m hs, trivial⟩, trivial⟩
  · rintro m z ⟨hp, -⟩
    exact Or.inr ⟨hp, trivial⟩
  · intro m z hz
    exact Or.inl ⟨trivial, (mem_horn_one_iff (Fin.last 1) 0 (by decide) _).2
      ((mem_range_ι₁_iff z).1 hz)⟩

/-- A homotopy prescribed on `prismEnds` extends over the prism on the last face, given lifts for
that face. -/
theorem LiftsOverSimplex.exists_extend_prism (hn : LiftsOverSimplex q n)
    (σ : (Δ[n + 1] : SSet.{u}) ⟶ B) (h₀ : (prismEnds n A : SSet.{u}) ⟶ E)
    (h₀q : ∀ m z (hz : z ∈ (prismEnds n A).obj m), q.app m (h₀.app m ⟨z, hz⟩) = σ.app m z.1.1) :
    ∃ h : ((((∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).unionProd A).unionProd
        (Λ[1, Fin.last 1] : (Δ[1] : SSet.{u}).Subcomplex) :
          (((Δ[n + 1] : SSet.{u}) ⊗ W) ⊗ Δ[1]).Subcomplex) : SSet.{u}) ⟶ E,
      (∀ m z (hz : z ∈ (prismEnds n A).obj m) (hz' : z ∈ _),
        h.app m ⟨z, hz'⟩ = h₀.app m ⟨z, hz⟩) ∧
      ∀ m z (hz : z ∈ _), q.app m (h.app m ⟨z, hz⟩) = σ.app m z.1.1 := by
  obtain ⟨G, hG, hGq⟩ := hn.exists_prism σ h₀ h₀q
  obtain ⟨h, hh₀, hhG⟩ := exists_desc_of_cover prismEnds_le (facePrism n W) facePrism_injective
    (fun m z ↦ Or.inr ⟨Or.inr ⟨δ_last_mem_boundary z.1, trivial⟩, trivial⟩) h₀ G hG
    fun m z hz ↦ mem_prismEnds_or_exists z hz
  refine ⟨h, fun m z hz _ ↦ hh₀ m z hz, fun m z hz ↦ ?_⟩
  rcases mem_prismEnds_or_exists z hz with hz₀ | ⟨y, rfl⟩
  · exact (congrArg (q.app m) (hh₀ m z hz₀)).trans (h₀q m z hz₀)
  · exact (congrArg (q.app m) (hhG m y)).trans (hGq m y)

end Prism

/-- The lifting property passes from a simplex to the next. -/
theorem LiftsOverSimplex.succ (hq : IsRightFibration_o q) {n : ℕ} (hn : LiftsOverSimplex q n) :
    LiftsOverSimplex q (n + 1) := by
  intro W A σ a ha
  let C := (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).unionProd A
  let D := (Λ[n + 1, Fin.last (n + 1)] : (Δ[n + 1] : SSet.{u}).Subcomplex).unionProd A
  have hDC : D ≤ C :=
    sup_le_sup le_rfl (Subcomplex.prod_monotone (horn_last_le_boundary n) le_rfl)
  have hD : rightAnodyne D.ι :=
    (rightAnodyne.arrow_mk_iso_iff (Arrow.isoMk (Subcomplex.unionProd.symmIso _ _) (β_ _ _) rfl)).1
      (rightAnodyne_unionProd_horn A (Fin.last_pos))
  have sqx : CommSq (Subcomplex.homOfLE hDC ≫ a) D.ι q (fst _ _ ≫ σ) :=
    ⟨by rw [Category.assoc, ha]; rfl⟩
  have := hD q hq
  obtain ⟨h₀, h₀0, h₀q⟩ := exists_cylinderEnds (q := q) hDC a sqx.lift (fst _ W ≫ σ) ha
    sqx.fac_right sqx.fac_left.symm
  obtain ⟨h, hh₀, hhq⟩ := hn.exists_extend_prism (A := A) σ h₀ h₀q
  have sq : CommSq h (C.unionProd (Λ[1, Fin.last 1] : (Δ[1] : SSet.{u}).Subcomplex)).ι q
      (fst _ _ ≫ fst _ W ≫ σ) :=
    ⟨SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ hhq m z.1 z.2⟩
  have := rightAnodyne_unionProd_endpoint C q hq
  refine ⟨ι₀ ≫ sq.lift, SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_, ?_⟩
  · obtain ⟨p, hp⟩ := z
    exact ((ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left m)
      ⟨_, Or.inr ⟨hp, trivial⟩⟩).trans (hh₀ m _
        (Or.inl (Or.inr ⟨hp, (mem_horn_one_iff 0 1 (by decide) _).2 fun _ ↦ rfl⟩)) _)).trans
          (h₀0 m p hp _)
  · rw [Category.assoc, sq.fac_right, ι₀_fst_assoc]

/-- A right fibration with contractible fibres is a trivial fibration. -/
theorem IsRightFibration_o.rlp_of_isWeakEquivalence_vertexFibre (hq : IsRightFibration_o q)
    (hF : ∀ σ : (Δ[0] : SSet.{u}) ⟶ B,
      Canon.IsWeakEquivalence (terminal.from (vertexFibre q σ : SSet.{u}))) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp q := by
  have hlift : ∀ n, LiftsOverSimplex q n := by
    intro n
    induction n with
    | zero => exact liftsOverSimplex_zero hq hF
    | succ n hn => exact hn.succ hq
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  let C := (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).unionProd (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
  let r : (C : SSet.{u}) ⟶ (∂Δ[n] : SSet.{u}) := Subcomplex.lift (C.ι ≫ fst _ _) (by
    rintro m - ⟨z, rfl⟩
    rcases z.2 with ⟨-, h⟩ | ⟨h, -⟩
    · exact h.elim
    · exact h)
  obtain ⟨b, hb, hbq⟩ := hlift n (⊥ : (Δ[0] : SSet.{u}).Subcomplex) g (r ≫ f) (by
    rw [Category.assoc, sq.w]
    rfl)
  refine ⟨⟨⟨lift (𝟙 _) (toPt_o _) ≫ b,
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_, ?_⟩⟩⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hb m)
      ⟨(x.1, (toPt_o _).app m x.1), Or.inr ⟨x.2, trivial⟩⟩
  · rw [Category.assoc, hbq, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

/-- A right anodyne map is an anodyne extension. -/
theorem anodyneExtensions_of_rightAnodyne {A B : SSet.{u}} {i : A ⟶ B} (hi : rightAnodyne i) :
    anodyneExtensions i :=
  fun _ _ p hp ↦ hi p fun _ k _ ↦ hp _ (modelCategoryQuillen.horn_ι_mem_J _ k)

/-- Every section of a trivial fibration is right anodyne. -/
theorem rightAnodyne_of_section {Z T : SSet.{u}} {p : Z ⟶ T}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) {s : T ⟶ Z} (hs : s ≫ p = 𝟙 T) :
    rightAnodyne s := by
  have hsp : ∀ m x, p.app m (s.app m x) = x := fun m x ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app hs m) x
  have : Mono s := mono_of_mono_fac hs
  let C := Subcomplex.range s
  let A : (Z ⊗ Δ[1]).Subcomplex :=
    C.prod ⊤ ⊔ (⊤ : Z.Subcomplex).prod (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex)
  let U : (Z ⊗ Δ[1]).Subcomplex := C.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hAU : A ≤ U := sup_le (fun m z hz ↦ Or.inr ⟨hz.1, trivial⟩)
    fun m z hz ↦ Or.inl ⟨trivial, (mem_boundary_one_iff _).2
      (Or.inl ((mem_horn_one_iff 0 1 (by decide) _).1 hz.2))⟩
  obtain ⟨f, hfA, hf₁⟩ := exists_desc_of_cover hAU ι₁ (fun m z z' e ↦ congrArg Prod.fst e)
    (fun m z ↦ Or.inl ⟨trivial, (mem_boundary_one_iff _).2 (Or.inr fun _ ↦ rfl)⟩)
    (A.ι ≫ fst Z Δ[1]) (p ≫ s) (fun m z hz ↦ by
      rcases hz with ⟨⟨x, hx⟩, -⟩ | ⟨-, he⟩
      · change z = s.app m (p.app m z)
        rw [show z = s.app m x from hx.symm, hsp]
      · exact absurd ((mem_horn_one_iff 0 1 (by decide) _).1 he 0)
          (show (1 : Fin 2) ≠ 0 by decide))
    fun m z hz ↦ by
      rcases hz with ⟨-, he⟩ | ⟨hx, -⟩
      · rcases (mem_boundary_one_iff _).1 he with he | he
        · exact Or.inl (Or.inr ⟨trivial, (mem_horn_one_iff 0 1 (by decide) _).2 he⟩)
        · exact Or.inr ((mem_range_ι₁_iff z).2 he)
      · exact Or.inl (Or.inl ⟨hx, trivial⟩)
  have := hp U.ι (inferInstanceAs (Mono _))
  have sq : CommSq f U.ι p (fst Z Δ[1] ≫ p) := by
    refine ⟨SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, hz⟩ ↦ ?_⟩
    by_cases hA : z ∈ A.obj m
    · exact congrArg (p.app m) (hfA m z hA)
    · rcases hz with ⟨-, he⟩ | ⟨hx, -⟩
      · rcases (mem_boundary_one_iff _).1 he with he | he
        · exact absurd (Or.inr ⟨trivial, (mem_horn_one_iff 0 1 (by decide) _).2 he⟩) hA
        · obtain ⟨x, rfl⟩ := (mem_range_ι₁_iff z).2 he
          exact (congrArg (p.app m) (hf₁ m x)).trans (hsp m _)
      · exact absurd (Or.inl ⟨hx, trivial⟩) hA
  have hC : rightAnodyne C.ι := by
    refine rightAnodyne_of_deformation C sq.lift ?_ ?_
    · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      have hx : (ι₀ : Z ⟶ Z ⊗ Δ[1]).app m x ∈ A.obj m :=
        Or.inr ⟨trivial, (mem_horn_one_iff 0 1 (by decide) _).2 fun _ ↦ rfl⟩
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left m) ⟨_, hAU m hx⟩).trans
        (hfA m _ hx)
    · rintro m z hz
      change sq.lift.app m z ∈ C.obj m
      rcases hz with ⟨-, he⟩ | ⟨hx, -⟩
      · have h1 := (mem_horn_one_iff (Fin.last 1) 0 (by decide) _).1 he
        obtain ⟨x, rfl⟩ := (mem_range_ι₁_iff z).2 h1
        rw [show sq.lift.app m ((ι₁ : Z ⟶ Z ⊗ Δ[1]).app m x) = s.app m (p.app m x) from
          (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left m)
            ⟨_, Or.inl ⟨trivial, (mem_boundary_one_iff _).2 (Or.inr h1)⟩⟩).trans (hf₁ m x)]
        exact ⟨_, rfl⟩
      · rw [show sq.lift.app m z = z.1 from
          (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left m)
            ⟨z, hAU m (Or.inl ⟨hx, trivial⟩)⟩).trans (hfA m z (Or.inl ⟨hx, trivial⟩))]
        exact hx
  rw [← Subfunctor.toRange_ι s]
  exact (rightAnodyne.cancel_left_of_respectsIso _ _).2 hC

/-- A trivial fibration has a section which is right anodyne. -/
theorem exists_rightAnodyne_section {Z T : SSet.{u}} {p : Z ⟶ T}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) :
    ∃ s : T ⟶ Z, Mono s ∧ rightAnodyne s ∧ s ≫ p = 𝟙 T := by
  have := hp (⊥ : T.Subcomplex).ι (inferInstanceAs (Mono _))
  have sq : CommSq (Subcomplex.isInitialBot.to Z) (⊥ : T.Subcomplex).ι p (𝟙 T) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  exact ⟨sq.lift, mono_of_mono_fac sq.fac_right, rightAnodyne_of_section hp sq.fac_right,
    sq.fac_right⟩

end SSet
