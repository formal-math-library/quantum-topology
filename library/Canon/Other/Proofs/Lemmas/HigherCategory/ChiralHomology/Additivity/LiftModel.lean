import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.CentreConfigurations
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.DiscsModel
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.LiftPart
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.OverPoints

/-!
# Families over lifts of aligned discs model all families

Let lifts over a partial grid `Y` be given for aligned discs in its discs, having these as their
discs. The chains of aligned discs, each with a family into `Y` factoring through the lifts of all
its discs, model the chains alone, and over each map of pointed sets the configurations of centres.
So they model all families into `Y`.

## Main definitions

* `Canon.PartialGrid.liftFamily`

## Main results

* `Canon.PartialGrid.isWeakEquivalence_liftFamily_fst`
* `Canon.PartialGrid.isWeakEquivalence_liftFamily_snd`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd)

namespace Canon.PartialGrid

variable {n : ℕ} {m : SegalGamma} {Y : PartialGrid n}

/-- A functor giving lifts with the given discs. -/
structure IsHullLift (H : LiftDiscs m Y ⥤ InertLift m Y) : Prop where
  comp : ∀ d, (H.obj d).obj.hom ≫ occupiedMap (liftHom (H.obj d)) = d.1
  ne_none : ∀ d t, (occupiedMap (liftHom (H.obj d))).toFun t ≠ none
  radius : ∀ d, (H.obj d).obj.right.left.radius ≤ d.2.radius
  centre : ∀ d s t, (H.obj d).obj.hom.toFun (active Y d.1 s) = some t →
    (H.obj d).obj.right.left.centre t = d.2.centre s

variable (H : LiftDiscs m Y ⥤ InertLift m Y)

/-- The families factoring through the lifts, on the vertices of the chains of discs. -/
noncomputable abbrev liftFamily :
    (nerve (LiftDiscs m Y)ᵒᵖ) _⦋0⦌ → (LittleDiscs.homSpace n m Y.size).Subcomplex :=
  fun t ↦ liftPart (H.obj (t.obj 0).unop)

/-- The last discs of a chain have the fewest families. -/
theorem liftFamily_pivot {k : ℕ} (t : (nerve (LiftDiscs m Y)ᵒᵖ) _⦋k⦌) : ∃ i₀, ∀ i,
    liftFamily H ((nerve _).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i₀).op t) ≤
      liftFamily H ((nerve _).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op t) :=
  ⟨Fin.last k, fun i ↦ liftPart_mono (H.map (t.map (homOfLE (Fin.le_last i))).unop)⟩

variable {H} (hH : IsHullLift H)

include hH

/-- The chains with families model the chains. -/
theorem isWeakEquivalence_liftFamily_fst :
    IsWeakEquivalence ((SSet.mappingSimplex (liftFamily H)).ι ≫ fst _ _) :=
  SSet.mappingSimplex.isWeakEquivalence_fst_of_pivot (liftFamily_pivot H)
    fun t ↦ isContractibleSSet_liftPart _ fun s ↦ hH.ne_none (t.obj 0).unop s

theorem map_of_mem_liftFamily (d : LiftDiscs m Y) {L : SimplexCategoryᵒᵖ}
    {x : (LittleDiscs.homSpace n m Y.size).obj L} (hx : x ∈ (liftPart (H.obj d)).obj L) :
    RectilinearFamily.map x = d.1 :=
  (map_of_mem_liftPart _ hx).trans (hH.comp d)

/-- The centres of a family through the lift of aligned discs lie in their boxes. -/
theorem centres_mem_box {β : m ⟶ Y.size} (d : DiscsOver Y β) {L : SimplexCategoryᵒᵖ}
    (x : (LittleDiscs.mapPart n m Y.size (· = β) : SSet.{0}).obj L)
    (hx : x.1 ∈ (liftPart (H.obj ⟨β, d⟩)).obj L) :
    (centresMap (active_injective Y β) (toFun_active Y β)).app L x ∈
      (singularIn d.box.configurations).obj L := by
  intro p
  refine Set.mem_of_eq_of_mem (congrArg (fun g : C(TopologicalSimplex L.unop.len,
    configurationsIn (targetCentres Y β) Y.radius) ↦ g p) (Equiv.apply_symm_apply _ _)) ?_
  intro s
  refine ⟨(mem_configurationsIn_centres (active_injective Y β) (toFun_active Y β) x.1 x.2 p).2 s,
    fun i ↦ ?_⟩
  obtain ⟨z, hz, hzx⟩ := hx
  let w := H.obj ⟨β, d⟩
  have hb : (w.obj.hom.toFun (active Y β s)).bind (occupiedMap (liftHom w)).toFun =
      some (target Y β s) :=
    (congrArg (fun φ : m ⟶ Y.size ↦ φ.toFun (active Y β s)) (hH.comp ⟨β, d⟩)).trans
      (toFun_active Y β s)
  obtain ⟨t, ht, htc⟩ := Option.bind_eq_some_iff.1 hb
  have hzt : z.map.toFun (active Y β s) = some t := by rw [hz]; exact ht
  have hn : n ≠ 0 := fun h ↦ by subst h; exact i.elim0
  have hc : Y.centre (target Y β s) + Y.radius • x.1.centre (active Y β s) p =
      d.centre s + w.obj.right.left.radius • z.centre (active Y β s) p := by
    rw [← hzx, compCentre_family z hzt htc, if_neg hn, smul_add, smul_smul, smul_smul,
      mul_inv_cancel₀ Y.radius_pos.ne', one_smul, mul_div_cancel₀ _ Y.radius_pos.ne',
      ← add_assoc, add_sub_cancel]
    exact congrArg (· + _) (hH.centre ⟨β, d⟩ s t ht)
  have h₁ := z.inside (active Y β s) p (hzt ▸ Option.some_ne_none t)
  have h₂ : |z.centre (active Y β s) p i| ≤ ‖z.centre (active Y β s) p‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z.centre (active Y β s) p) i
  obtain ⟨h₃, h₄⟩ := abs_le.1 h₂
  have h₅ := hH.radius ⟨β, d⟩
  have h₆ := z.radius_pos (active Y β s) p
  have h₇ : 0 < w.obj.right.left.radius := w.obj.right.left.radius_pos
  show (Y.centre (target Y β s) + Y.radius • x.1.centre (active Y β s) p) i ∈ Set.Ioo _ _
  rw [hc]
  simp only [AlignedDiscs.box, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Ioo]
  constructor <;> nlinarith

omit hH

/-- The discs over one map of pointed sets among all. -/
noncomputable def componentIncl (β : m ⟶ Y.size) : (DiscsOver Y β)ᵒᵈ ⥤ (LiftDiscs m Y)ᵒᵖ where
  obj d := op ⟨β, OrderDual.ofDual d⟩
  map u := (homOfLE (Sigma.mk_le_mk_iff.2 (show _ ≤ _ from u.le))).op

variable (H) in
/-- The families over one map of pointed sets factoring through the lifts. -/
noncomputable abbrev componentFamily (β : m ⟶ Y.size) : (nerve (DiscsOver Y β)ᵒᵈ) _⦋0⦌ →
    (LittleDiscs.mapPart n m Y.size (· = β) : SSet.{0}).Subcomplex :=
  fun t ↦ (liftPart (H.obj ⟨β, OrderDual.ofDual (t.obj 0)⟩)).preimage
    (LittleDiscs.mapPart n m Y.size (· = β)).ι

include hH

/-- Over one map of pointed sets the families through the lifts model the families. -/
theorem isWeakEquivalence_componentFamily_snd (hn : n ≠ 0) (β : m ⟶ Y.size) :
    IsWeakEquivalence ((SSet.mappingSimplex (componentFamily H β)).ι ≫ snd _ _) := by
  let g := centresMap (active_injective Y β) (toFun_active Y β)
  have hle : ∀ t, componentFamily H β t ≤
      (AlignedDiscs.boxFamily (targetCentres Y β) Y.radius t).preimage g :=
    fun _ _ x hx ↦ centres_mem_box hH _ x hx
  have hmap : IsWeakEquivalence (SSet.mappingSimplex.map hle) := by
    refine SSet.mappingSimplex.isWeakEquivalence_map_of_pivot hle (fun {k} t ↦
      ⟨Fin.last k, fun i ↦ ⟨fun L x hx ↦ liftPart_mono (H.map ((componentIncl β).map
          (t.map (homOfLE (Fin.le_last i)))).unop) L hx,
        singularIn.mono (AlignedBox.monotone_configurations
          (AlignedDiscs.monotone_box (t.map (homOfLE (Fin.le_last i))).le))⟩⟩) fun t ↦ ?_
    let d : LiftDiscs m Y := ⟨β, OrderDual.ofDual (t.obj 0)⟩
    let u : (liftPart (H.obj d) : SSet.{0}) ⟶ (componentFamily H β t : SSet.{0}) :=
      { app := fun L ↦ ↾fun x ↦ ⟨⟨x.1, map_of_mem_liftFamily hH d x.2⟩, x.2⟩
        naturality := fun _ _ _ ↦ rfl }
    have : IsIso u := ⟨⟨
      { app := fun L ↦ ↾fun x ↦ ⟨x.1.1, x.2⟩
        naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩⟩
    exact isWeakEquivalence_of_isContractibleSSet _ (.of_isWeakEquivalence u (.of_isIso u)
      (isContractibleSSet_liftPart _ (hH.ne_none d))) singularIn.isContractible
  have hg : IsWeakEquivalence g := isWeakEquivalence_centresMap (active_injective Y β)
    (toFun_active Y β) (fun _ h ↦ exists_active Y β h) hn
  have h₂ := hmap.comp (AlignedDiscs.isWeakEquivalence_snd Y.radius_pos
    (targetCentres_apply_eq_or Y β))
  have e : SSet.mappingSimplex.map hle ≫ (SSet.mappingSimplex
      (AlignedDiscs.boxFamily (targetCentres Y β) Y.radius)).ι ≫ snd _ _ =
      ((SSet.mappingSimplex (componentFamily H β)).ι ≫ snd _ _) ≫ g :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  rw [e] at h₂
  exact (IsWeakEquivalence.comp_iff_left hg).1 h₂

/-- **The families through the lifts model all families.** -/
theorem isWeakEquivalence_liftFamily_snd (hn : n ≠ 0) :
    IsWeakEquivalence ((SSet.mappingSimplex (liftFamily H)).ι ≫ snd _ _) := by
  let label : LittleDiscs.homSpace n m Y.size ⟶ discreteSSet (m ⟶ Y.size) :=
    { app := fun L ↦ ↾fun z ↦ RectilinearFamily.map z
      naturality := fun _ _ _ ↦ rfl }
  let part : ∀ β, (SSet.mappingSimplex (componentFamily H β) : SSet.{0}) ⟶
      (SSet.mappingSimplex (liftFamily H) : SSet.{0}) := fun β ↦
    SSet.Subcomplex.lift ((SSet.mappingSimplex (componentFamily H β)).ι ≫
      CartesianMonoidalCategory.lift (fst _ _ ≫ nerveMap (componentIncl β))
        (snd _ _ ≫ (LittleDiscs.mapPart n m Y.size (· = β)).ι)) (by
      rintro L - ⟨z, rfl⟩ i
      exact z.2 i)
  refine IsWeakEquivalence.of_overPoints label part (fun β ↦ (LittleDiscs.mapPart n m _ (· = β)).ι)
    (fun β ↦ (SSet.mappingSimplex (componentFamily H β)).ι ≫ snd _ _) (fun β ↦ rfl)
    (fun β L ↦ ⟨?_, Set.ext fun z ↦ ⟨?_, fun hz ↦ ?_⟩⟩)
    (fun β L ↦ ⟨fun a b e ↦ Subtype.ext e,
      Set.ext fun z ↦ ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩⟩)
    (isWeakEquivalence_componentFamily_snd hH hn)
  · intro a b e
    refine Subtype.ext (Prod.ext ?_ (Subtype.ext (congrArg (fun z ↦ z.1.2) e)))
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
    have h := congrArg (fun z : (SSet.mappingSimplex (liftFamily H) : SSet.{0}).obj L ↦
      (z.1.1.obj i).unop) e
    exact eq_of_heq (Sigma.mk.inj_iff.1 h).2
  · rintro ⟨y, rfl⟩
    exact y.1.2.2
  · have hz' : RectilinearFamily.map z.1.2 = β := hz
    have hβ : ∀ i, ∃ d : DiscsOver Y β, (z.1.1.obj i).unop = ⟨β, d⟩ := fun i ↦ by
      have e : (z.1.1.obj i).unop.1 = β :=
        (map_of_mem_liftFamily hH _ (z.2 i)).symm.trans hz'
      rcases hi : (z.1.1.obj i).unop with ⟨β', d⟩
      rw [hi] at e
      subst e
      exact ⟨d, rfl⟩
    choose d hd using hβ
    let c : (nerve (DiscsOver Y β)ᵒᵈ).obj L :=
      { obj := fun i ↦ OrderDual.toDual (d i)
        map := fun {i j} u ↦ homOfLE (show d j ≤ d i from Sigma.mk_le_mk_iff.1
          (hd j ▸ hd i ▸ (z.1.1.map u).unop.le)) }
    refine ⟨⟨(c, ⟨z.1.2, hz'⟩), fun i ↦ ?_⟩, Subtype.ext (Prod.ext ?_ rfl)⟩
    · show z.1.2 ∈ (liftPart (H.obj ⟨β, d i⟩)).obj L
      rw [← hd i]
      exact z.2 i
    · exact CategoryTheory.Functor.ext (fun i ↦ Opposite.unop_injective (hd i).symm)
        fun _ _ _ ↦ Subsingleton.elim _ _

end Canon.PartialGrid
