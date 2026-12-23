import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.PointedModel
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSpace.LatchingPart
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalGamma.Face
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The delooping of a pointed injectively fibrant diagram is injectively fibrant

A map out of a multi-simplicial space into the delooping extends along a trivial cofibration one
degree in the first index at a time. An extension in degree `a` is a map out of the product of the
corepresentable diagram at `⟨a⟩` with that level, given on the maps which factor through a face
and on the latching part, a trivial cofibration; these maps agree as two faces meet in a common one.

## Main results

* `Canon.GammaSpace.isInjectivelyFibrant_deloop`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits

namespace Canon

/-- The union product with a subcomplex whose inclusion is a weak equivalence includes by one. -/
theorem isWeakEquivalence_unionProd {U T : SSet.{0}} (S : U.Subcomplex) (C : T.Subcomplex)
    (hC : IsWeakEquivalence C.ι) : IsWeakEquivalence (S.unionProd C).ι := by
  have : Mono ((S : SSet) ◁ C.ι) :=
    ⟨fun g h e ↦ CartesianMonoidalCategory.hom_ext _ _
      (by simpa using e =≫ CartesianMonoidalCategory.fst _ _)
      ((cancel_mono C.ι).1 (by simpa using e =≫ CartesianMonoidalCategory.snd _ _))⟩
  exact (IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isPushout
    (SSet.Subcomplex.unionProd.isPushout S C) (hC.whiskerLeft _))).1 (hC.whiskerLeft _)

namespace GammaSpace

open MultiSimplicialSpace SegalGamma

variable {n : ℕ} {P : GammaSpace.{0} n}

/-- The action of a pointed map at a fixed index. -/
abbrev act (P : GammaSpace.{0} n) {s t : SegalGamma} {k : (MultiSimplex n)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} (g : s ⟶ t) (y : (P.obj (s, k)).obj l) : (P.obj (t, k)).obj l :=
  (P.map (Prod.mkHom g (𝟙 k))).app l y

theorem act_act {r s t : SegalGamma} {k : (MultiSimplex n)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (g : r ⟶ s) (g' : s ⟶ t) (y : (P.obj (r, k)).obj l) :
    act P g' (act P g y) = act P (g ≫ g') y :=
  (map_map_apply P _ _ y).trans
    (congrArg (fun q ↦ (P.map q).app l y) (Prod.ext rfl (Category.id_comp _)))

theorem act_id {t : SegalGamma} {k : (MultiSimplex n)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (y : (P.obj (t, k)).obj l) : act P (𝟙 t) y = y :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (P.map_id (t, k)) l) y

variable {A B C : SimplexCategoryᵒᵖ ⥤ MultiSimplicialSpace.{0} n}

/-- Restriction along a map of ordinals of a simplex at fixed other indices. -/
abbrev restrictAt (C : SimplexCategoryᵒᵖ ⥤ MultiSimplicialSpace.{0} n) {a b : SimplexCategory}
    (θ : a ⟶ b) {k : (MultiSimplex n)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : ((C.obj (op b)).obj k).obj l) : ((C.obj (op a)).obj k).obj l :=
  ((C.map θ.op).app k).app l z

theorem restrictAt_restrictAt {a b c : SimplexCategory} (θ : a ⟶ b) (η : b ⟶ c)
    {k : (MultiSimplex n)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : ((C.obj (op c)).obj k).obj l) :
    restrictAt C θ (restrictAt C η z) = restrictAt C (θ ≫ η) z :=
  (ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app (C.map_comp η.op θ.op) k) l) z).symm

theorem restrictAt_id {a : SimplexCategory} {k : (MultiSimplex n)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : ((C.obj (op a)).obj k).obj l) : restrictAt C (𝟙 a) z = z :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (C.map_id (op a)) k) l) z

theorem app_restrictAt {D : SimplexCategoryᵒᵖ ⥤ MultiSimplicialSpace.{0} n} (F : C ⟶ D)
    {a b : SimplexCategory} (θ : a ⟶ b) {k : (MultiSimplex n)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : ((C.obj (op b)).obj k).obj l) :
    ((F.app (op a)).app k).app l (restrictAt C θ z) =
      restrictAt D θ (((F.app (op b)).app k).app l z) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app (F.naturality θ.op) k) l) z

section NextValue

variable (i : A ⟶ B) (u : A ⟶ P.deloop.slice) {m : ℕ}
  (v : B.obj (op ⦋m⦌) ⟶ P.deloop.slice.obj (op ⦋m⦌))

/-- The values prescribed on a map out of `⟨m + 1⟩` and a simplex of degree `m + 1` by a map `u` on
`A` and `v` in degree `m`: by a face, by `A`, by a degeneracy. -/
def IsNextValue (j : SegalGamma × (MultiSimplex n)ᵒᵖ) (l : SimplexCategoryᵒᵖ)
    (f : SegalGamma.mk (m + 1) ⟶ j.1) (b : ((B.obj (op ⦋m + 1⦌)).obj j.2).obj l)
    (y : (P.obj j).obj l) : Prop :=
  (∃ p g, face (SimplexCategory.δ p) ≫ g = f ∧
    y = act P g ((v.app j.2).app l (restrictAt B (SimplexCategory.δ p) b))) ∨
  (∃ x, ((i.app _).app j.2).app l x = b ∧
    y = act P f (((u.app (op ⦋m + 1⦌)).app j.2).app l x)) ∨
  ∃ q c, restrictAt B (SimplexCategory.σ q) c = b ∧
    y = act P f (act P (face (SimplexCategory.σ q)) ((v.app j.2).app l c))

variable {i u v}

/-- A prescribed value is unique. -/
theorem IsNextValue.unique [∀ a k, Mono ((i.app a).app k)]
    (h0 : ∀ k l, Nonempty (Unique (((P.level 0).obj k).obj l)))
    (hfit : i.app (op ⦋m⦌) ≫ v = u.app (op ⦋m⦌))
    (hend : ∀ e : (⦋m⦌ : SimplexCategory) ⟶ ⦋m⦌,
      B.map e.op ≫ v = v ≫ P.deloop.slice.map e.op)
    {j l f b y y'} (h : IsNextValue i u v j l f b y) (h' : IsNextValue i u v j l f b y') :
    y = y' := by
  obtain ⟨t, k⟩ := j
  let ii : ∀ {a : SimplexCategory}, ((A.obj (op a)).obj k).obj l →
      ((B.obj (op a)).obj k).obj l := fun x ↦ ((i.app _).app k).app l x
  let uu : ∀ {a : SimplexCategory}, ((A.obj (op a)).obj k).obj l →
      (P.obj (SegalGamma.mk a.len, k)).obj l := fun {a} x ↦ ((u.app (op a)).app k).app l x
  let vv : ((B.obj (op ⦋m⦌)).obj k).obj l → (P.obj (SegalGamma.mk m, k)).obj l :=
    fun c ↦ (v.app k).app l c
  have ii_rest : ∀ {a b : SimplexCategory} (θ : a ⟶ b) (x : ((A.obj (op b)).obj k).obj l),
      ii (restrictAt A θ x) = restrictAt B θ (ii x) := fun θ x ↦ app_restrictAt i θ x
  have uu_rest : ∀ {a b : SimplexCategory} (θ : a ⟶ b) (x : ((A.obj (op b)).obj k).obj l),
      uu (restrictAt A θ x) = act P (face θ) (uu x) := fun θ x ↦ app_restrictAt u θ x
  have vv_ii : ∀ x : ((A.obj (op ⦋m⦌)).obj k).obj l, vv (ii x) = uu x := fun x ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hfit k) l) x
  have vv_rest : ∀ (e : (⦋m⦌ : SimplexCategory) ⟶ ⦋m⦌) (c : ((B.obj (op ⦋m⦌)).obj k).obj l),
      vv (restrictAt B e c) = act P (face e) (vv c) := fun e c ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (hend e) k) l) c
  have ii_inj : ∀ {a : SimplexCategory}, Function.Injective (ii (a := a)) := fun {a} ↦
    (mono_iff_injective (((i.app (op a)).app k).app l)).1 inferInstance
  let Q : (SegalGamma.mk (m + 1) ⟶ t) → ((B.obj (op ⦋m + 1⦌)).obj k).obj l →
      (P.obj (t, k)).obj l → Prop := fun f b y ↦
    (∃ p g, face (SimplexCategory.δ p) ≫ g = f ∧
      y = act P g (vv (restrictAt B (SimplexCategory.δ p) b))) ∨
    (∃ x, ii x = b ∧ y = act P f (uu x)) ∨
    ∃ q c, restrictAt B (SimplexCategory.σ q) c = b ∧
      y = act P f (act P (face (SimplexCategory.σ q)) (vv c))
  have hface : ∀ {p g f b y}, face (SimplexCategory.δ p) ≫ g = f → Q f b y →
        y = act P g (vv (restrictAt B (SimplexCategory.δ p) b)) := by
    intro p g f b y hf h
    rcases h with ⟨p', g', hf', rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨q, c, rfl, rfl⟩
    · rcases eq_or_ne p p' with rfl | hp
      · obtain ⟨s, hs⟩ : ∃ s, SimplexCategory.δ p ≫ s = 𝟙 (⦋m⦌ : SimplexCategory) := by
          cases p using Fin.lastCases with
          | last => exact ⟨_, SimplexCategory.δ_comp_σ_succ' (Fin.succ_last _).symm⟩
          | cast x => exact ⟨_, SimplexCategory.δ_comp_σ_self⟩
        rw [face_cancel hs (hf'.trans hf.symm)]
        
      · cases m with
        | zero =>
          -- both are the point
          obtain ⟨_⟩ := h0 k l
          rw [show g' = g from SegalGamma.Hom.ext (funext fun z : Fin 0 ↦ z.elim0)]
          exact congrArg (act P g) (Subsingleton.elim (α := ((P.level 0).obj k).obj l) _ _)
        | succ m =>
          obtain ⟨d', d, h', hd, rfl, rfl⟩ :=
            exists_common_face hp.symm g' g (hf'.trans hf.symm)
          rw [← act_act, ← act_act]
          refine congrArg (act P h') ?_
          -- degenerate both back to the level of `v`
          have hr : ∀ {w w' : (P.obj (SegalGamma.mk m, k)).obj l},
              act P (face (SimplexCategory.σ (n := m) 0)) w =
                act P (face (SimplexCategory.σ 0)) w' → w = w' := fun {w w'} h ↦ by
            have := congrArg
              (act P (face (SimplexCategory.δ (Fin.castSucc (0 : Fin (m + 1)))))) h
            rwa [act_act, act_act, ← face_comp, SimplexCategory.δ_comp_σ_self, face_id, act_id,
              act_id] at this
          refine hr ?_
          rw [act_act, act_act, ← face_comp, ← face_comp]
          refine (vv_rest _ _).symm.trans (Eq.trans ?_ (vv_rest _ _))
          rw [restrictAt_restrictAt, restrictAt_restrictAt, Category.assoc, Category.assoc, hd]
    · rw [← hf]
      change act P (_ ≫ g) (uu x) = act P g (vv (restrictAt B _ (ii x)))
      rw [← ii_rest, vv_ii, uu_rest, act_act]
    · rw [← hf, restrictAt_restrictAt, vv_rest, face_comp, act_act, act_act]
      exact congrArg (fun z ↦ act P z (vv c)) (Category.assoc _ _ _).symm
  replace h : Q f b y := h
  replace h' : Q f b y' := h'
  rcases h with ⟨p, g, hf, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨q, c, rfl, rfl⟩
  · exact (hface hf h').symm
  · rcases h' with ⟨p, g, hf, rfl⟩ | ⟨x', hx, rfl⟩ | ⟨q, c, hc, rfl⟩
    · exact hface hf (Or.inr (Or.inl ⟨x, rfl, rfl⟩))
    · rw [ii_inj hx]
    · -- a degenerate simplex of `A`
      have hc' : ii (restrictAt A (SimplexCategory.δ q.castSucc) x) = c := by
        change restrictAt B _ c = ii x at hc
        rw [ii_rest, ← hc, restrictAt_restrictAt, SimplexCategory.δ_comp_σ_self, restrictAt_id]
      have hx : restrictAt A (SimplexCategory.σ q)
          (restrictAt A (SimplexCategory.δ q.castSucc) x) = x :=
        ii_inj (by rw [ii_rest, hc']; exact hc)
      change act P f (uu x) = act P f (act P _ (vv c))
      rw [← hc', vv_ii, ← uu_rest, hx]
  · rcases h' with ⟨p, g, hf, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨q', c', hc, rfl⟩
    · exact hface hf (Or.inr (Or.inr ⟨q, c, rfl, rfl⟩))
    · change ii x = _ at hx
      have hc' : ii (restrictAt A (SimplexCategory.δ q.castSucc) x) = c := by
        rw [ii_rest, hx, restrictAt_restrictAt, SimplexCategory.δ_comp_σ_self, restrictAt_id]
      have hx' : restrictAt A (SimplexCategory.σ q)
          (restrictAt A (SimplexCategory.δ q.castSucc) x) = x :=
        ii_inj (by rw [ii_rest, hc', hx])
      change act P f (act P _ (vv c)) = act P f (uu x)
      rw [← hc', vv_ii, ← uu_rest, hx']
    · rcases eq_or_ne q' q with rfl | hq
      · have : c' = c := by
          have := congrArg (restrictAt B (SimplexCategory.δ q'.castSucc)) hc
          rwa [restrictAt_restrictAt, restrictAt_restrictAt, SimplexCategory.δ_comp_σ_self,
            restrictAt_id, restrictAt_id] at this
        rw [this]
      · obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq hq
        cases m with
        | zero => exact p.elim0
        | succ m =>
          obtain ⟨r, hr, θ, hθ⟩ := exists_δ_comp_σ q p
          obtain ⟨η, hη⟩ := exists_σ_comp q p
          -- `c` is degenerate along `p`
          have hcp : restrictAt B (SimplexCategory.σ p ≫ SimplexCategory.δ p.castSucc) c = c := by
            have hcθ : c = restrictAt B (SimplexCategory.σ p) (restrictAt B θ c') := by
              rw [restrictAt_restrictAt, ← hθ, ← restrictAt_restrictAt, hc, restrictAt_restrictAt,
                hr, restrictAt_id]
            rw [hcθ, restrictAt_restrictAt, Category.assoc, SimplexCategory.δ_comp_σ_self,
              Category.comp_id]
          have hc' : restrictAt B
              (SimplexCategory.δ (q.succAbove p).castSucc ≫ SimplexCategory.σ q) c = c' := by
            rw [← restrictAt_restrictAt, ← hc, restrictAt_restrictAt,
              SimplexCategory.δ_comp_σ_self, restrictAt_id]
          change act P f (act P _ (vv c)) = act P f (act P _ (vv c'))
          refine congrArg (act P f) ?_
          have hv : vv c = act P (face (SimplexCategory.σ p ≫ SimplexCategory.δ p.castSucc))
              (vv c) := by rw [← vv_rest, hcp]
          rw [← hc', vv_rest, act_act, ← face_comp, hv, act_act, act_act, ← face_comp, ← face_comp]
          refine congrArg (fun e ↦ act P (face e) (vv c)) ?_
          simp only [Category.assoc]
          rw [reassoc_of% hη, SimplexCategory.δ_comp_σ_self_assoc]

/-- The prescribed values are natural. -/
theorem IsNextValue.map {j j' : SegalGamma × (MultiSimplex n)ᵒᵖ} (α : j ⟶ j') {l f b y}
    (h : IsNextValue i u v j l f b y) :
    IsNextValue i u v j' l (f ≫ α.1) (((B.obj (op ⦋m + 1⦌)).map α.2).app l b)
      ((P.map α).app l y) := by
  have hα : ∀ {s : SegalGamma} (g : s ⟶ j.1) (w : (P.obj (s, j.2)).obj l),
      (P.map α).app l (act P g w) =
        act P (g ≫ α.1) ((P.map (Prod.mkHom (𝟙 s) α.2)).app l w) := fun g w ↦ by
    refine (map_map_apply P _ _ w).trans (Eq.trans ?_ (map_map_apply P _ _ w).symm)
    exact congrArg (fun q ↦ (P.map q).app l w) (Prod.ext (Category.id_comp _).symm
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  have hk : ∀ {s t : SegalGamma} (g : s ⟶ t) (w : (P.obj (s, j.2)).obj l),
      (P.map (Prod.mkHom (𝟙 t) α.2)).app l (act P g w) =
        act P g ((P.map (Prod.mkHom (𝟙 s) α.2)).app l w) := fun g w ↦ by
    refine (map_map_apply P _ _ w).trans (Eq.trans ?_ (map_map_apply P _ _ w).symm)
    exact congrArg (fun q ↦ (P.map q).app l w) (Prod.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  have hD : ∀ {a : SimplexCategory} (w : (P.obj (SegalGamma.mk a.len, j.2)).obj l),
      ((P.deloop.slice.obj (op a)).map α.2).app l w =
        (P.map (Prod.mkHom (𝟙 (SegalGamma.mk a.len)) α.2)).app l w := fun {a} w ↦
    congrArg (fun q ↦ (P.map q).app l w) (Prod.ext (ofSimplex.map_id (op a)) rfl)
  rcases h with ⟨p, g, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨q, c, rfl, rfl⟩
  · refine Or.inl ⟨p, g ≫ α.1, (Category.assoc _ _ _).symm, (hα g _).trans ?_⟩
    refine congrArg (act P _) ((hD _).symm.trans ?_)
    refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app (v.naturality α.2) l) _).symm.trans ?_
    exact congrArg (fun c ↦ (v.app _).app l c) (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((B.map (SimplexCategory.δ p).op).naturality α.2) l) b).symm
  · refine Or.inr (Or.inl ⟨((A.obj _).map α.2).app l x, ConcreteCategory.congr_hom
      (NatTrans.congr_app ((i.app _).naturality α.2) l) x, (hα f _).trans ?_⟩)
    exact congrArg (act P _) ((hD _).symm.trans (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((u.app _).naturality α.2) l) x).symm)
  · refine Or.inr (Or.inr ⟨q, ((B.obj _).map α.2).app l c, ConcreteCategory.congr_hom
      (NatTrans.congr_app ((B.map (SimplexCategory.σ q).op).naturality α.2) l) c,
      (hα f _).trans ?_⟩)
    refine congrArg (act P _) ((hk _ _).trans (congrArg (act P _) ((hD _).symm.trans ?_)))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (v.naturality α.2) l) c).symm

/-- The prescribed values are simplicial. -/
theorem IsNextValue.degeneracy {j : SegalGamma × (MultiSimplex n)ᵒᵖ} {l l' : SimplexCategoryᵒᵖ}
    (g : l ⟶ l') {f b y} (h : IsNextValue i u v j l f b y) :
    IsNextValue i u v j l' f (((B.obj (op ⦋m + 1⦌)).obj j.2).map g b) ((P.obj j).map g y) := by
  rcases h with ⟨p, f', rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨q, c, rfl, rfl⟩
  · refine Or.inl ⟨p, f', rfl, (NatTrans.naturality_apply _ g _).symm.trans ?_⟩
    exact congrArg (act P _) ((NatTrans.naturality_apply (v.app j.2) g _).symm.trans
      (congrArg (fun c ↦ (v.app j.2).app l' c)
        (NatTrans.naturality_apply ((B.map (SimplexCategory.δ p).op).app j.2) g b).symm))
  · refine Or.inr (Or.inl ⟨((A.obj _).obj j.2).map g x,
      NatTrans.naturality_apply ((i.app _).app j.2) g x,
      (NatTrans.naturality_apply _ g _).symm.trans ?_⟩)
    exact congrArg (act P _) (NatTrans.naturality_apply ((u.app _).app j.2) g x).symm
  · refine Or.inr (Or.inr ⟨q, ((B.obj _).obj j.2).map g c,
      NatTrans.naturality_apply ((B.map (SimplexCategory.σ q).op).app j.2) g c,
      (NatTrans.naturality_apply _ g _).symm.trans ?_⟩)
    exact congrArg (act P _) ((NatTrans.naturality_apply _ g _).symm.trans
      (congrArg (act P _) (NatTrans.naturality_apply (v.app j.2) g c).symm))

end NextValue

/-- An extension in one degree in the first index, natural in the endomorphisms of that degree,
gives one in the next degree, compatible with faces and degeneracies. -/
theorem exists_extension_next (hP : IsInjectivelyFibrant P)
    (h0 : ∀ k l, Nonempty (Unique (((P.level 0).obj k).obj l))) (i : A ⟶ B)
    [∀ a k, Mono ((i.app a).app k)] (hi : ∀ a k, IsWeakEquivalence ((i.app a).app k))
    (u : A ⟶ P.deloop.slice) {m : ℕ} (v : B.obj (op ⦋m⦌) ⟶ P.deloop.slice.obj (op ⦋m⦌))
    (hfit : i.app (op ⦋m⦌) ≫ v = u.app (op ⦋m⦌))
    (hend : ∀ e : (⦋m⦌ : SimplexCategory) ⟶ ⦋m⦌,
      B.map e.op ≫ v = v ≫ P.deloop.slice.map e.op) :
    ∃ v' : B.obj (op ⦋m + 1⦌) ⟶ P.deloop.slice.obj (op ⦋m + 1⦌),
      i.app (op ⦋m + 1⦌) ≫ v' = u.app (op ⦋m + 1⦌) ∧
      (∀ p, B.map (SimplexCategory.δ p).op ≫ v =
        v' ≫ P.deloop.slice.map (SimplexCategory.δ p).op) ∧
      ∀ q, B.map (SimplexCategory.σ q).op ≫ v' =
        v ≫ P.deloop.slice.map (SimplexCategory.σ q).op := by
  classical
  let W : SegalGamma × (MultiSimplex n)ᵒᵖ ⥤ SSet.{0} :=
    (CategoryTheory.Prod.fst _ _ ⋙ coyoneda.obj (op (SegalGamma.mk (m + 1))) ⋙
      Functor.const SimplexCategoryᵒᵖ) ⊗ (CategoryTheory.Prod.snd _ _ ⋙ B.obj (op ⦋m + 1⦌))
  let L : ∀ j : SegalGamma × (MultiSimplex n)ᵒᵖ,
      SSet.Subcomplex ((Functor.const SimplexCategoryᵒᵖ).obj (SegalGamma.mk (m + 1) ⟶ j.1) :
        SSet.{0}) := fun j ↦
    { obj := fun _ ↦ {f | ∃ p g, face (SimplexCategory.δ p) ≫ g = f}
      map := fun _ _ h ↦ h }
  let iS : ∀ k : (MultiSimplex n)ᵒᵖ,
      (A ⋙ (evaluation _ _).obj k) ⟶ (B ⋙ (evaluation _ _).obj k) := fun k ↦
    Functor.whiskerRight i _
  let S : ∀ j, SSet.Subcomplex (W.obj j) := fun j ↦
    (L j).unionProd (latchingPart (iS j.2) (m + 1) Finset.univ)
  have hmemS : ∀ {j : SegalGamma × (MultiSimplex n)ᵒᵖ} {l} (z : (W.obj j).obj l),
      z ∈ (S j).obj l ↔ z.2 ∈ (latchingPart (iS j.2) (m + 1) Finset.univ).obj l ∨
        ∃ p g, face (SimplexCategory.δ p) ≫ g = z.1 := fun {j l} z ↦
    SSet.Subcomplex.mem_unionProd_iff (L j) (latchingPart (iS j.2) (m + 1) Finset.univ) z
  have hmem : ∀ {j : SegalGamma × (MultiSimplex n)ᵒᵖ} {l} (z : (W.obj j).obj l),
      z ∈ (S j).obj l → ∃ y, IsNextValue i u v j l z.1 z.2 y := by
    intro j l z hz
    rcases (hmemS z).1 hz with hb | ⟨p, g, hg⟩
    · rcases (mem_latchingPart_iff (iS j.2) _ _).1 hb with ⟨x, hx⟩ | ⟨q, -, c, hc⟩
      · exact ⟨_, Or.inr (Or.inl ⟨x, hx, rfl⟩)⟩
      · exact ⟨_, Or.inr (Or.inr ⟨q, c, hc, rfl⟩)⟩
    · exact ⟨_, Or.inl ⟨p, g, hg, rfl⟩⟩
  have hS : ∀ {j j' : SegalGamma × (MultiSimplex n)ᵒᵖ} (α : j ⟶ j') {l} (z : (W.obj j).obj l),
      z ∈ (S j).obj l → (W.map α).app l z ∈ (S j').obj l := by
    intro j j' α l z hz
    refine (hmemS _).2 ?_
    rcases (hmemS z).1 hz with hb | ⟨p, g, hg⟩
    · refine Or.inl ((mem_latchingPart_iff (iS j'.2) _ _).2 ?_)
      rcases (mem_latchingPart_iff (iS j.2) _ _).1 hb with ⟨x, hx⟩ | ⟨q, hq, c, hc⟩
      · exact Or.inl ⟨((A.obj _).map α.2).app l x, (ConcreteCategory.congr_hom
          (NatTrans.congr_app ((i.app _).naturality α.2) l) x).trans
            (congrArg (((B.obj (op ⦋m + 1⦌)).map α.2).app l) hx)⟩
      · exact Or.inr ⟨q, hq, ((B.obj (op ⦋m⦌)).map α.2).app l c, (ConcreteCategory.congr_hom
          (NatTrans.congr_app ((B.map (SimplexCategory.σ q).op).naturality α.2) l) c).trans
            (congrArg (((B.obj (op ⦋m + 1⦌)).map α.2).app l) hc)⟩
    · exact Or.inr ⟨p, g ≫ α.1, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ α.1) hg)⟩
  let val : ∀ j l, (S j : SSet).obj l → (P.obj j).obj l := fun j l z ↦ (hmem z.1 z.2).choose
  have val_eq : ∀ {j : SegalGamma × (MultiSimplex n)ᵒᵖ} {l} (z : (S j : SSet).obj l) {y},
      IsNextValue i u v j l z.1.1 z.1.2 y → val j l z = y := fun {j l} z {y} h ↦
    IsNextValue.unique h0 hfit hend (hmem z.1 z.2).choose_spec h
  let w : subdiagram W S hS ⟶ P :=
    { app := fun j ↦
        { app := fun l ↦ ↾val j l
          naturality := fun l l' g ↦ ConcreteCategory.hom_ext _ _ fun z ↦
            val_eq ((S j : SSet).map g z) ((hmem z.1 z.2).choose_spec.degeneracy g) }
      naturality := fun j j' α ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        val_eq (((subdiagram W S hS).map α).app l z) ((hmem z.1 z.2).choose_spec.map α) }
  have hι : IsLevelwiseWeakEquivalence (subdiagramι W S hS) := fun j ↦
    haveI : ∀ a, Mono ((iS j.2).app a) := fun a ↦ inferInstanceAs (Mono ((i.app a).app j.2))
    isWeakEquivalence_unionProd (L j) _
      (isWeakEquivalence_latchingPart (iS j.2) (fun a ↦ hi a j.2) _ _)
  obtain ⟨E, hE⟩ := hP (subdiagramι W S hS) (mono_subdiagramι W S hS) hι w
  have hE' : ∀ {t : SegalGamma} {k l} (f : SegalGamma.mk (m + 1) ⟶ t)
      (b : ((B.obj (op ⦋m + 1⦌)).obj k).obj l) (hz : ((f, b) : (W.obj (t, k)).obj l) ∈
        (S (t, k)).obj l) {y}, IsNextValue i u v (t, k) l f b y →
      (E.app (t, k)).app l ((f, b) : (W.obj (t, k)).obj l) = y := fun {t k l} f b hz {y} h ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hE _) _)
      (⟨_, hz⟩ : (S _ : SSet).obj _)).trans (val_eq ⟨_, hz⟩ h)
  let v' : B.obj (op ⦋m + 1⦌) ⟶ P.deloop.slice.obj (op ⦋m + 1⦌) :=
    { app := fun k ↦
        { app := fun l ↦ ↾fun b ↦
            (E.app (SegalGamma.mk (m + 1), k)).app l
              ((𝟙 _, b) : (W.obj (SegalGamma.mk (m + 1), k)).obj l)
          naturality := fun l l' g ↦ ConcreteCategory.hom_ext _ _ fun b ↦
            NatTrans.naturality_apply (E.app (SegalGamma.mk (m + 1), k)) g
              ((𝟙 _, b) : (W.obj (SegalGamma.mk (m + 1), k)).obj l) }
      naturality := fun k k' α ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun b ↦ by
        refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app
          (E.naturality (Prod.mkHom (𝟙 (SegalGamma.mk (m + 1))) α)) l)
            ((𝟙 _, b) : (W.obj (SegalGamma.mk (m + 1), k)).obj l)).trans
          (congrArg (fun q ↦ (P.map q).app l _)
            (Prod.ext (ofSimplex.map_id (op ⦋m + 1⦌)).symm rfl)))
        exact congrArg ((E.app (SegalGamma.mk (m + 1), k')).app l)
          (Prod.ext (Category.id_comp _).symm rfl) }
  refine ⟨v', ?_, fun p ↦ ?_, fun q ↦ ?_⟩ <;>
    refine NatTrans.ext (funext fun k ↦ SSet.hom_ext fun l ↦
      ConcreteCategory.hom_ext _ _ fun b ↦ ?_)
  · exact (hE' (𝟙 _) (((i.app _).app k).app l b) ((hmemS _).2
      (Or.inl ((mem_latchingPart_iff (iS k) _ _).2 (Or.inl ⟨b, rfl⟩))))
        (Or.inr (Or.inl ⟨b, rfl, rfl⟩))).trans (act_id _)
  · refine (act_id _).symm.trans ?_
    refine Eq.trans ?_ ((congrArg ((E.app (SegalGamma.mk m, k)).app l)
      (show ((face (SimplexCategory.δ p), b) : (W.obj (SegalGamma.mk m, k)).obj l) =
          (W.map (Prod.mkHom (face (SimplexCategory.δ p)) (𝟙 k))).app l
            ((𝟙 _, b) : (W.obj (SegalGamma.mk (m + 1), k)).obj l) from Prod.ext
        (Category.id_comp (face (SimplexCategory.δ p))).symm
        (show b = ((B.obj (op ⦋m + 1⦌)).map (𝟙 k)).app l b by
          rw [(B.obj (op ⦋m + 1⦌)).map_id]
          rfl))).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (E.naturality
          (Prod.mkHom (face (SimplexCategory.δ p)) (𝟙 k))) l)
            ((𝟙 _, b) : (W.obj (SegalGamma.mk (m + 1), k)).obj l)))
    exact (hE' (face (SimplexCategory.δ p)) b ((hmemS _).2
      (Or.inr ⟨p, 𝟙 _, Category.comp_id _⟩)) (Or.inl ⟨p, 𝟙 _, Category.comp_id _, rfl⟩)).symm
  · exact (hE' (𝟙 _) (restrictAt B (SimplexCategory.σ q) b) ((hmemS _).2
      (Or.inl ((mem_latchingPart_iff (iS k) _ _).2 (Or.inr ⟨q, Finset.mem_univ _, b, rfl⟩))))
        (Or.inr (Or.inr ⟨q, b, rfl, rfl⟩))).trans (act_id _)

/-- The delooping of an injectively fibrant diagram whose level at `⟨0⟩` is a point is injectively
fibrant. -/
theorem isInjectivelyFibrant_deloop (hP : IsInjectivelyFibrant P)
    (h0 : ∀ k l, Nonempty (Unique (((P.level 0).obj k).obj l))) :
    IsInjectivelyFibrant P.deloop := by
  intro A B i hi hw u
  let i' : MultiSimplicialSpace.slice A ⟶ MultiSimplicialSpace.slice B :=
    { app := sliceMap i
      naturality := fun _ _ θ ↦ NatTrans.ext (funext fun _ ↦ i.naturality _) }
  let u' : MultiSimplicialSpace.slice A ⟶ P.deloop.slice :=
    { app := sliceMap u
      naturality := fun _ _ θ ↦ NatTrans.ext (funext fun _ ↦ u.naturality _) }
  have : ∀ a k, Mono ((i'.app a).app k) := fun a k ↦
    inferInstanceAs (Mono (i.app (op ((MultiSimplex.cons n).obj (a.unop, k.unop)))))
  let Good : ∀ m : ℕ,
      ((MultiSimplicialSpace.slice B).obj (op ⦋m⦌) ⟶ P.deloop.slice.obj (op ⦋m⦌)) → Prop :=
    fun m v ↦
    i'.app (op ⦋m⦌) ≫ v = u'.app (op ⦋m⦌) ∧
      ∀ e : (⦋m⦌ : SimplexCategory) ⟶ ⦋m⦌,
        (MultiSimplicialSpace.slice B).map e.op ≫ v = v ≫ P.deloop.slice.map e.op
  have hstep : ∀ m v, Good m v → ∃ v', Good (m + 1) v' ∧
      (∀ p, (MultiSimplicialSpace.slice B).map (SimplexCategory.δ p).op ≫ v =
        v' ≫ P.deloop.slice.map (SimplexCategory.δ p).op) ∧
      ∀ q, (MultiSimplicialSpace.slice B).map (SimplexCategory.σ q).op ≫ v' =
        v ≫ P.deloop.slice.map (SimplexCategory.σ q).op := fun m v hv ↦ by
    obtain ⟨v', h₁, h₂, h₃⟩ := exists_extension_next hP h0 i'
      (fun a k ↦ hw (op ((MultiSimplex.cons n).obj (a.unop, k.unop)))) u' v hv.1 hv.2
    refine ⟨v', ⟨h₁, fun e ↦ ?_⟩, h₂, h₃⟩
    by_cases he : Function.Injective e.toOrderHom
    · have : Mono e := SimplexCategory.mono_iff_injective.2 he
      rw [SimplexCategory.eq_id_of_mono e, op_id, (MultiSimplicialSpace.slice B).map_id,
        P.deloop.slice.map_id,
        Category.id_comp, Category.comp_id]
    · obtain ⟨q, θ, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective e he
      obtain ⟨p, θ', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ fun hθ ↦ by
        have := Fintype.card_le_of_surjective _ hθ
        simp at this
      simp only [op_comp, Functor.map_comp, Category.assoc, h₃, reassoc_of% hv.2 θ', reassoc_of% h₂]
  -- degree `0`: the point
  have hpt : ∀ k l, Subsingleton (((P.deloop.slice.obj (op ⦋0⦌)).obj k).obj l) := fun k l ↦ by
    obtain ⟨_⟩ := h0 k l
    exact inferInstanceAs (Subsingleton (((P.level 0).obj k).obj l))
  let v₀ : (MultiSimplicialSpace.slice B).obj (op ⦋0⦌) ⟶ P.deloop.slice.obj (op ⦋0⦌) :=
    { app := fun k ↦
        { app := fun l ↦ ↾fun _ ↦ ((h0 k l).some).default
          naturality := fun l l' g ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
            (hpt k l').elim _ _ }
      naturality := fun k k' α ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        (hpt k' l).elim _ _ }
  have hv₀ : Good 0 v₀ := ⟨NatTrans.ext (funext fun k ↦ SSet.hom_ext fun l ↦
    ConcreteCategory.hom_ext _ _ fun _ ↦ (hpt k l).elim _ _), fun _ ↦
      NatTrans.ext (funext fun k ↦ SSet.hom_ext fun l ↦
        ConcreteCategory.hom_ext _ _ fun _ ↦ (hpt k l).elim _ _)⟩
  let F : ∀ m : ℕ, {v // Good m v} := fun m ↦
    Nat.rec ⟨v₀, hv₀⟩ (fun m v ↦ ⟨_, (hstep m v.1 v.2).choose_spec.1⟩) m
  have hF : ∀ {b c : ℕ} (θ : (⦋b⦌ : SimplexCategory) ⟶ ⦋c⦌),
      (MultiSimplicialSpace.slice B).map θ.op ≫ (F b).1 = (F c).1 ≫ P.deloop.slice.map θ.op := by
    suffices h : ∀ (s b c : ℕ), b + c = s → ∀ θ : (⦋b⦌ : SimplexCategory) ⟶ ⦋c⦌,
        (MultiSimplicialSpace.slice B).map θ.op ≫ (F b).1 = (F c).1 ≫ P.deloop.slice.map θ.op from
      fun {b c} θ ↦ h _ b c rfl θ
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro b c hs θ
      by_cases hsurj : Function.Surjective θ.toOrderHom
      · by_cases hinj : Function.Injective θ.toOrderHom
        · obtain rfl : b = c := by simpa using Fintype.card_of_bijective ⟨hinj, hsurj⟩
          exact (F b).2.2 θ
        · cases b with
          | zero => exact (hinj (fun x y _ ↦ Subsingleton.elim (α := Fin 1) x y)).elim
          | succ b =>
            obtain ⟨q, θ', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective θ hinj
            simp only [op_comp, Functor.map_comp, Category.assoc]
            erw [(hstep b (F b).1 (F b).2).choose_spec.2.2 q, reassoc_of% ih (b + c) (by omega) b c
              rfl θ']
      · cases c with
        | zero => exact (hsurj fun x ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩).elim
        | succ c =>
          obtain ⟨p, θ', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ hsurj
          simp only [op_comp, Functor.map_comp, Category.assoc]
          rw [ih (b + c) (by omega) b c rfl θ']
          erw [reassoc_of% (hstep c (F c).1 (F c).2).choose_spec.2.1 p]
  -- the first index split off and back
  let ρ : ∀ j : MultiSimplex (n + 1),
      (MultiSimplex.cons n).obj ((MultiSimplex.uncons n).obj j) ⟶ j := fun j ↦
    Fin.cases (motive := fun x ↦ (MultiSimplex.cons n).obj _ x ⟶ j x) (𝟙 _) fun _ ↦ 𝟙 _
  have hρ : ∀ {j j' : MultiSimplex (n + 1)} (α : j ⟶ j'),
      ρ j ≫ α = (MultiSimplex.cons n).map ((MultiSimplex.uncons n).map α) ≫ ρ j' := fun α ↦ by
    funext x
    cases x using Fin.cases with
    | zero => exact (Category.id_comp (α 0)).trans (Category.comp_id (α 0)).symm
    | succ x => exact (Category.id_comp (α x.succ)).trans (Category.comp_id (α x.succ)).symm
  have hDρ : ∀ j, P.deloop.map (ρ j).op = 𝟙 (P.deloop.obj (op j)) := fun j ↦
    ((prodOpEquiv SimplexCategory).functor ⋙ Functor.prod SegalGamma.ofSimplex (𝟭 _) ⋙ P).map_id
      (op ((MultiSimplex.uncons n).obj j))
  let w₀ : ∀ j : MultiSimplex (n + 1),
      B.obj (op ((MultiSimplex.cons n).obj ((MultiSimplex.uncons n).obj j))) ⟶
        P.deloop.obj (op j) := fun j ↦
    (F (j 0).len).1.app (op ((MultiSimplex.uncons n).obj j).2)
  have key : ∀ {j j' : MultiSimplex (n + 1)} (α : j' ⟶ j),
      B.map ((MultiSimplex.cons n).map ((MultiSimplex.uncons n).map α)).op ≫ w₀ j' =
        w₀ j ≫ P.deloop.map α.op := fun {j j'} α ↦ by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    let S := MultiSimplicialSpace.slice B
    let g := ((MultiSimplex.uncons n).map α).2.op
    let θ : (⦋(j' 0).len⦌ : SimplexCategory) ⟶ ⦋(j 0).len⦌ := α 0
    have h₀ : (B.map ((MultiSimplex.cons n).map ((MultiSimplex.uncons n).map α)).op).app l z =
        ((S.map θ.op).app _).app l (((S.obj (op ⦋(j 0).len⦌)).map g).app l z) := by
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (B.map_comp _ _) l) z)
      refine congrArg (fun q ↦ (B.map (Quiver.Hom.op q)).app l z) (funext fun x ↦ ?_)
      cases x using Fin.cases with
      | zero => exact (Category.comp_id (α 0)).symm
      | succ x => exact (Category.id_comp (α x.succ)).symm
    refine (congrArg ((w₀ j').app l) h₀).trans ?_
    refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (hF θ) _) l) _).trans ?_
    refine (congrArg (((P.deloop.slice.map θ.op).app _).app l) (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((F (j 0).len).1.naturality g) l) z)).trans ?_
    refine (map_map_apply P _ _ _).trans ?_
    refine congrArg (fun q ↦ (P.map q).app l ((w₀ j).app l z)) (Prod.ext ?_ ?_)
    · refine Eq.trans (congrArg (· ≫ _) (ofSimplex.map_id (op (j 0)))) ?_
      exact Category.id_comp (ofSimplex.map (α 0).op)
    · exact Category.comp_id g
  refine ⟨{ app := fun j ↦ B.map (ρ j.unop).op ≫ w₀ j.unop, naturality := fun j j' α ↦ ?_ },
    NatTrans.ext (funext fun j ↦ ?_)⟩
  · rw [← B.map_comp_assoc]
    refine (congrArg (fun q ↦ B.map q ≫ w₀ j'.unop)
      (show α ≫ (ρ j'.unop).op = (ρ j.unop).op ≫
          ((MultiSimplex.cons n).map ((MultiSimplex.uncons n).map α.unop)).op from
        congrArg Quiver.Hom.op (hρ α.unop))).trans ?_
    rw [B.map_comp, Category.assoc, key α.unop, Category.assoc]
    rfl
  refine (i.naturality_assoc (ρ j.unop).op _).symm.trans ?_
  refine (congrArg (A.map (ρ j.unop).op ≫ ·) (NatTrans.congr_app (F (j.unop 0).len).2.1
    (op ((MultiSimplex.uncons n).obj j.unop).2))).trans ?_
  refine (u.naturality (ρ j.unop).op).trans ?_
  rw [hDρ]
  exact Category.comp_id _

end GammaSpace

end Canon
