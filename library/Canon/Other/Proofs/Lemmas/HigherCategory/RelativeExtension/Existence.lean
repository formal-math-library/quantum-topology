import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Cell
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Extend

/-!
# Existence of relative left Kan extensions

For a quasicategory over the nerve of `I`, a diagram of quasicategories on `I` and a section on
the simplices with all vertices having a property: if the diagram on the slice over every other
vertex has a colimit which every map of the diagram keeps, the section extends strictly to all
simplices so that its cocone at each such vertex is a colimit after every map of the diagram.

## Main results

* `Canon.RelativeExtension.exists_extension`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open SSet.overVertex (initialFace collapseMap extendLast)

universe u

namespace Canon.RelativeExtension

open RelativeJoin

variable {I : Type} [SmallCategory I] {X : SSet.{u}}
  (p : X ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I)) {F : I ⥤ SSet.{u}}
  (P : X _⦋0⦌ → Prop)

theorem rightIncl_zero_eq_const (a : SimplexCategory) :
    rightIncl 0 a = SimplexCategory.const ⦋0⦌ ⦋a.len + 1⦌ (Fin.last _) :=
  hom_ext fun i ↦ Fin.ext (show a.len + 1 + (i : ℕ) = a.len + 1 by
    rw [show i = 0 from Subsingleton.elim (α := Fin 1) _ _]
    rfl)

theorem joinMap_zero_eq_extendLast {a b : SimplexCategory} (f : a ⟶ b) :
    joinMap 0 f = extendLast f :=
  hom_ext fun z ↦ by
    show joinFun (n := 0) f z = (extendLast f).toOrderHom z
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := a.len) (n := 0) z
    · rw [joinFun_left]
      exact (SSet.overVertex.extendLast_castSucc f i).symm
    · rw [joinFun_right]
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact (SSet.overVertex.extendLast_last f).symm

theorem collapse_eq_collapseMap {a : SimplexCategory} (s : a ⟶ ⦋0⦌) (t : a ⟶ ⦋1⦌) :
    collapse s t = collapseMap a t :=
  hom_ext fun i ↦ by
    show (if t.toOrderHom i = 0 then left i else right (s.toOrderHom i)) =
      if t.toOrderHom i = 0 then i.castSucc else Fin.last _
    split_ifs
    · rfl
    · exact Fin.ext (show a.len + 1 + (s.toOrderHom i : ℕ) = a.len + 1 by
        rw [show s.toOrderHom i = 0 from Subsingleton.elim (α := Fin 1) _ _]
        rfl)

/-- The slice over a vertex as a slice over a simplex of dimension `0`. -/
def sliceIso (x : X _⦋0⦌) : (slice P x : SSet.{u}) ≅ overSimplex P x where
  hom :=
    { app := fun a ↦ ↾fun σ ↦ ⟨σ.1.1, by
        refine ⟨?_, fun i ↦ (congrArg P ?_).mp (forget_mem P σ i)⟩
        · rw [rightIncl_zero_eq_const]
          exact σ.1.2
        · exact map_vertexMap (initialFace a.unop) σ.1.1 i⟩
      naturality := fun a b g ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext
        (congrArg (fun θ : joinObj 0 b.unop ⟶ joinObj 0 a.unop ↦ X.map θ.op σ.1.1)
          (joinMap_zero_eq_extendLast g.unop).symm) }
  inv :=
    { app := fun a ↦ ↾fun κ ↦ ⟨⟨κ.1, by rw [← rightIncl_zero_eq_const]; exact κ.2.1⟩, fun i ↦ by
        let e : (SSet.overVertex x).obj a := ⟨κ.1, by rw [← rightIncl_zero_eq_const]; exact κ.2.1⟩
        refine (congrArg P ?_).mp (κ.2.2 i)
        exact (map_vertexMap (initialFace a.unop) κ.1 i).symm.trans
          (NatTrans.naturality_apply (SSet.overVertex.forget x) (vertexMap i).op e).symm⟩
      naturality := fun a b g ↦ ConcreteCategory.hom_ext _ _ fun κ ↦ Subtype.ext (Subtype.ext
        (congrArg (fun θ : joinObj 0 b.unop ⟶ joinObj 0 a.unop ↦ X.map θ.op κ.1)
          (joinMap_zero_eq_extendLast g.unop))) }
  hom_inv_id := rfl
  inv_hom_id := rfl

variable {P}

theorem extendOver_eq_joinEl {x : X _⦋0⦌} {c : I} (h : vertexObj p x ⟶ c) {a : SimplexCategoryᵒᵖ}
    (σ : (slice P x : SSet.{u}).obj a) :
    extendOver p h σ = (overMap p (h : lastObj p x ⟶ c)).app _
      (joinEl p P x ((sliceIso P x).hom.app a σ)) :=
  (overMap_mk h _ _).symm

variable {p}

theorem isColimitCylinder_precomp_of_isIso {K B Y : SSet.{u}} [SSet.Quasicategory Y] (q : K ⟶ B)
    [IsIso q] {k : B ⊗ Δ[1] ⟶ Y} {z : Y _⦋0⦌} (hk : SSet.IsColimitCylinder k z) :
    SSet.IsColimitCylinder (q ▷ Δ[1] ≫ k) z :=
  isColimitCylinder_precomp_of_rlp (fun _ _ _ _ ↦ inferInstance) hk

variable [SSet.Quasicategory X] [∀ c, SSet.Quasicategory (F.obj c)]
  (Φ₀ : PartialSection p F fun {m} σ ↦ σ ∈ (X.fullSubcomplex_o P).obj m)

/-- A stage of the extension: a section on short suffixes extending the given one, with colimit
cocones at the vertices without the property. -/
def IsStage {n : ℕ} (Φ : PartialSection p F fun {m} σ ↦ Short P n (m := m) σ) : Prop :=
  (∀ {c : I} {m : SimplexCategoryᵒᵖ} (x : (over p c : SSet.{u}).obj m)
    (h : under x ∈ (X.fullSubcomplex_o P).obj m),
      Φ.val c x ((short_zero_iff.2 h).mono (Nat.zero_le n)) = Φ₀.val c x h) ∧
  ∀ hn : 1 ≤ n, HasPointColimits Φ hn

variable (hcol : ∀ x : X _⦋0⦌, ¬ P x → ∃ (k : (slice P x : SSet.{u}) ⊗ Δ[1] ⟶
  F.obj (vertexObj p x)) (z : (F.obj (vertexObj p x)) _⦋0⦌),
    SSet.ι₀ ≫ k = sliceDiagram p Φ₀ x (𝟙 _) ∧ ∀ (c : I) (h : vertexObj p x ⟶ c),
      SSet.IsColimitCylinder (k ≫ F.map h) ((F.map h).app _ z))

include hcol in
omit [SSet.Quasicategory X] in
theorem exists_firstCell {Φ : PartialSection p F fun {m} σ ↦ Short P 0 (m := m) σ}
    (hΦ : IsStage Φ₀ Φ) (x : X _⦋0⦌) (hx : ¬ P (firstVertex x)) :
    ∃ C : Cell Φ x, ∀ (c : I) (g : lastObj p x ⟶ c),
      SSet.IsColimitCylinder (pointCollapse C.fill ≫ F.map g) ((F.map g).app _ C.apex) := by
  have hx' : ¬ P x := fun h ↦ hx ((congrArg P ?_).mp h)
  · obtain ⟨k, z, hk₀, hk⟩ := hcol x hx'
    refine exists_pointCell Φ x ((sliceIso P x).inv ▷ Δ[1] ≫ k) z ?_ ?_ fun c g ↦ ?_
    · rw [SSet.ι₀_comp_assoc, hk₀]
      refine NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun κ ↦ ?_)
      let σ := (sliceIso P x).inv.app a κ
      have hmem : Short P 0 (X.map (leftIncl 0 a.unop).op (under (joinEl p P x κ))) :=
        short_zero_iff.2 (forget_mem P σ)
      have he : (over p (lastObj p x) : SSet.{u}).map (leftIncl 0 a.unop).op (joinEl p P x κ) =
          (sliceOver p (𝟙 (vertexObj p x))).app a σ := by
        refine congrArg ((over p (lastObj p x) : SSet.{u}).map (leftIncl 0 a.unop).op)
          (Eq.trans ?_ (extendOver_eq_joinEl p (𝟙 (vertexObj p x)) σ).symm)
        exact (overMap_id_apply _).symm
      exact ((missValue_of_short (hx := short_join κ)
        (missed_of_missesRight (missesRight_leftIncl a.unop)) hmem).trans
          ((Φ.val_congr he hmem (short_zero_iff.2 (forget_mem P σ))).trans
            (hΦ.1 _ (forget_mem P σ)))).symm
    · have h := hk _ (𝟙 (vertexObj p x))
      obtain ⟨_, H, hH, -⟩ := h
      have h₁ := H.h₁
      rw [hH, F.map_id, Category.comp_id] at h₁
      rw [SSet.ι₁_comp_assoc, h₁, SSet.comp_const]
      rfl
    · rw [Category.assoc]
      exact isColimitCylinder_precomp_of_isIso _ (hk c g)
  · exact ((congrArg (fun θ : ⦋0⦌ ⟶ ⦋0⦌ ↦ X.map θ.op x)
      (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) (vertexMap 0) (𝟙 _))).trans (X.map_id_apply _ x)).symm

include hcol in
theorem exists_stage_succ {n : ℕ} {Φ : PartialSection p F fun {m} σ ↦ Short P n (m := m) σ}
    (hΦ : IsStage Φ₀ Φ) :
    ∃ Φ' : PartialSection p F fun {m} σ ↦ Short P (n + 1) (m := m) σ, IsStage Φ₀ Φ' ∧
      ∀ {c : I} {m : SimplexCategoryᵒᵖ} (x : (over p c : SSet.{u}).obj m)
        (h : Short P n (under x)), Φ'.val c x (h.mono (Nat.le_succ n)) = Φ.val c x h := by
  have hext : ∀ (Φ' : PartialSection p F fun {m} σ ↦ Short P (n + 1) (m := m) σ),
      (∀ {c : I} {m : SimplexCategoryᵒᵖ} (x : (over p c : SSet.{u}).obj m)
        (h : Short P n (under x)), Φ'.val c x (h.mono (Nat.le_succ n)) = Φ.val c x h) →
      ∀ {c : I} {m : SimplexCategoryᵒᵖ} (x : (over p c : SSet.{u}).obj m)
        (h : under x ∈ (X.fullSubcomplex_o P).obj m),
          Φ'.val c x ((short_zero_iff.2 h).mono (Nat.zero_le _)) = Φ₀.val c x h :=
    fun Φ' h' _ _ x h ↦ (h' x ((short_zero_iff.2 h).mono (Nat.zero_le n))).trans (hΦ.1 x h)
  obtain _ | n := n
  · choose C hC using exists_firstCell Φ₀ hcol hΦ
    obtain ⟨Φ', h₀, hfill, hapex⟩ := exists_extend C
    refine ⟨Φ', ⟨hext Φ' h₀, fun _ x hx c g ↦ ?_⟩, h₀⟩
    have hx' : ¬ P (firstVertex x) := fun h ↦ hx ((congrArg P ?_).mp h)
    · have e₁ : pointFamily Φ' le_rfl x = (C x hx').fill :=
        NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun κ ↦
          hfill x hx' (a := a.unop) κ)
      have e₂ : pointValue Φ' le_rfl x = (C x hx').apex := hapex x hx'
      rw [e₁, e₂]
      exact hC x hx' c g
    · exact (congrArg (fun θ : ⦋0⦌ ⟶ ⦋0⦌ ↦ X.map θ.op x)
        (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) (vertexMap 0) (𝟙 _))).trans (X.map_id_apply _ x)
  · have hn : 1 ≤ n + 1 := Nat.le_add_left 1 n
    obtain ⟨Φ', h₀, -, -⟩ := exists_extend fun ρ hρ ↦ (exists_cell Φ hn (hΦ.2 hn) ρ hρ).some
    refine ⟨Φ', ⟨hext Φ' h₀, fun hn' x hx c g ↦ ?_⟩, h₀⟩
    have e₁ : pointFamily Φ' hn' x = pointFamily Φ hn x :=
      NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun κ ↦
        h₀ _ ((short_join κ).mono hn))
    have e₂ : pointValue Φ' hn' x = pointValue Φ hn x := h₀ _ ((short_top x).mono hn)
    rw [e₁, e₂]
    exact hΦ.2 hn x hx c g

include hcol in
/-- A section on the simplices with all vertices having a property extends to a section whose
cocone at every other vertex is a colimit after every map of the diagram. -/
theorem exists_extension : ∃ Φ : PartialSection p F fun {_} _ ↦ True,
    (∀ (c : I) {m : SimplexCategoryᵒᵖ} (x : (over p c : SSet.{u}).obj m)
      (h : under x ∈ (X.fullSubcomplex_o P).obj m), Φ.val c x trivial = Φ₀.val c x h) ∧
    ∀ x : X _⦋0⦌, ¬ P x → ∀ (c : I) (h : vertexObj p x ⟶ c),
      SSet.IsColimitCylinder (sliceCocone p (P := P) Φ x h) (vertexValue p Φ x h) := by
  let Stage := fun n ↦
    {Φ : PartialSection p F fun {m} σ ↦ Short P n (m := m) σ // IsStage Φ₀ Φ}
  have hnext : ∀ n (S : Stage n), ∃ S' : Stage (n + 1),
      ∀ {c : I} {m : SimplexCategoryᵒᵖ} (x : (over p c : SSet.{u}).obj m)
        (h : Short P n (under x)), S'.1.val c x (h.mono (Nat.le_succ n)) = S.1.val c x h :=
    fun n S ↦ (exists_stage_succ Φ₀ hcol S.2).elim fun Φ' h ↦ ⟨⟨Φ', h.1⟩, h.2⟩
  choose next hnext using hnext
  let start : Stage 0 := ⟨
    { val := fun c _ x h ↦ Φ₀.val c x (short_zero_iff.1 h)
      val_map := fun g x h h' ↦ Φ₀.val_map g x (short_zero_iff.1 h) (short_zero_iff.1 h')
      val_push := fun a _ x h ↦ Φ₀.val_push a x (short_zero_iff.1 h) },
    fun _ _ ↦ rfl, fun hn ↦ absurd hn (Nat.not_succ_le_zero 0)⟩
  let S : ∀ n, Stage n := Nat.rec start fun n ih ↦ next n ih
  obtain ⟨Φ, hΦ⟩ := exists_union (fun n ↦ (S n).1) fun n ↦ hnext n (S n)
  refine ⟨Φ, fun c {m} x h ↦ hΦ 0 x (short_zero_iff.2 h), fun x hx c h ↦ ?_⟩
  have hc := isColimitCylinder_precomp_of_isIso (sliceIso P x).hom
    ((S 1).2.2 le_rfl x hx c h)
  have e : vertexValue p Φ x h = (F.map h).app _ (pointValue (S 1).1 le_rfl x) := by
    refine Eq.trans (Φ.val_congr ?_ _ trivial)
      ((Φ.val_push h (topEl p x) trivial).trans (congrArg _ (hΦ 1 (topEl p x) (short_top x))))
    exact (congrArg (mk p x) (Category.id_comp h).symm).trans (overMap_mk h x _).symm
  rw [e]
  refine (congrArg (fun k ↦ SSet.IsColimitCylinder k _) ?_).mp hc
  refine NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
  let κ := (sliceIso P x).hom.app a σ.1
  let t := SSet.stdSimplex.objEquiv σ.2
  symm
  show Φ.val c ((over p c : SSet.{u}).map (collapseMap a.unop t).op (extendOver p h σ.1)) trivial =
    (F.map h).app _ ((F.obj _).map (collapse (n := 0) (SimplexCategory.const a.unop ⦋0⦌ 0) t).op
      ((S 1).1.val _ (joinEl p P x κ) ((short_join κ).mono le_rfl)))
  rw [collapse_eq_collapseMap]
  refine Eq.trans ?_ (congrArg
    (fun v ↦ (F.map h).app _ ((F.obj (vertexObj p x)).map (collapseMap a.unop t).op v))
    (hΦ 1 (joinEl p P x κ) (short_join κ)))
  refine Eq.trans ?_ (NatTrans.naturality_apply (F.map h) (collapseMap a.unop t).op _).symm
  refine Eq.trans ?_ (congrArg ((F.obj c).map (collapseMap a.unop t).op)
    (Φ.val_push h (joinEl p P x κ) trivial))
  refine Eq.trans (Φ.val_congr ?_ _ trivial) (Φ.val_map _ _ trivial trivial)
  exact congrArg ((over p c : SSet.{u}).map (collapseMap a.unop t).op)
    (extendOver_eq_joinEl p h σ.1)

end Canon.RelativeExtension
