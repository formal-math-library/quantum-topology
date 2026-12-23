/-
The staircase triangulation of the cylinder over a triangulated surface.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Staircase.Proofs.Push
import Canon.Lemmas.StringNet.CylinderWithoutDiscs
import Canon.Lemmas.TuraevViro.CylinderCells.OppositeRoots
import Canon.Lemmas.TuraevViro.Simplicial.Proofs.CobordismOperator

/-!
# The operator of the staircase

The staircase over a closed triangulated surface is a triangulated cobordism from the surface to
itself. Its layers act as the operators of their vertices, so that the operator of its cell
decomposition is that of the cylinder with the product decomposition.

## Main results

* `TuraevViro.map_stair`: the operator of the staircase is the operator of the cylinder.
* `TuraevViro.isOperator_stair`: the same for its cell decomposition.
-/

universe w v u

open PreAbstractSimplicialComplex CategoryTheory MonoidalCategory TensorCat StringNet
open ShortProofs.TuraevViroExtended

namespace TuraevViro

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} (S : DiscClosure K P v)
  (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] (Y : ι → Center C)
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

/-- The state sum of a staircase is the product of the operators of its vertices. -/
theorem exists_stateSum_stair_eq (c : Finset (Fin n)) (hc : DiscsIn S c) :
    ∃ l : List (Fin n), l.Nodup ∧ (∀ p, p ∈ l ↔ p ∉ c) ∧
      (stairEnds S hc).stateSum k (stairSigns _ K P) Y r D =
        (l.map fun p => (surfaceVertexOperator k S Y r p)).prod := by
  classical
  induction h : cᶜ.card generalizing c with
  | zero =>
    obtain rfl : c = Finset.univ := by
      simpa [Finset.card_eq_zero, Finset.compl_eq_empty_iff] using h
    refine ⟨[], List.nodup_nil, by simp, ?_⟩
    refine SurfaceEnds.stateSum_eq_id k Y r D (stairEnds S hc) _ ?_ (g := copyBase Finset.univ) ?_
      (fun s hs => hs.1) copyBase_bottomCopy ?_
    · exact funext fun a => topCopy_of_mem (Finset.mem_univ a)
    · refine fun x y hxy => ?_
      rcases copy_lt_iff.1 hxy with h | ⟨-, -, h⟩
      · exact h
      · exact absurd (Finset.mem_univ _) (notMem_of_copyLevel h)
    · intro x
      exact copy_ext (copyBase_bottomCopy _)
        ((copyLevel_bottomCopy _).trans (copyLevel_of_mem (Finset.mem_univ _)).symm)
  | succ m ih =>
    obtain ⟨p, hp, hmin⟩ : ∃ p ∉ c, ∀ a ∉ c, p ≤ a := by
      have hne : cᶜ.Nonempty := Finset.card_pos.1 (by omega)
      exact ⟨cᶜ.min' hne, Finset.mem_compl.1 (Finset.min'_mem _ _),
        fun a ha => Finset.min'_le _ _ (Finset.mem_compl.2 ha)⟩
    obtain ⟨c, hp', rfl⟩ : ∃ c', p ∈ c' ∧ c'.erase p = c :=
      ⟨insert p c, Finset.mem_insert_self p c, Finset.erase_insert hp⟩
    replace hmin : ∀ a ∉ c, p < a := fun a ha =>
      lt_of_le_of_ne (hmin a fun h => ha (Finset.mem_of_mem_erase h)) fun e => ha (e ▸ hp')
    have he : DiscsIn S (Finset.univ.erase p) := fun j d hd =>
      ⟨Finset.mem_erase.2 ⟨(Finset.mem_erase.1 (hc j d hd).1).1, Finset.mem_univ _⟩,
        Finset.mem_erase.2 ⟨(Finset.mem_erase.1 (hc j d hd).2).1, Finset.mem_univ _⟩⟩
    have hc' : DiscsIn S c := fun j d hd =>
      ⟨Finset.mem_of_mem_erase (hc j d hd).1, Finset.mem_of_mem_erase (hc j d hd).2⟩
    obtain ⟨l, hl, hlc, h'⟩ := ih c hc' (by
      rw [Finset.compl_erase, Finset.card_insert_of_notMem fun h' => Finset.mem_compl.1 h' hp'] at h
      omega)
    refine ⟨p :: l, List.nodup_cons.2 ⟨fun h => (hlc p).1 h hp', hl⟩, fun q => ?_, ?_⟩
    · rw [List.mem_cons, hlc, Finset.mem_erase, not_and_or, not_not]
    · rw [← stairEnds_stateSum_erase S hp' hmin k Y r D hc hc' he,
        layerEnds_stateSum k Y r D he, h', List.map_cons, List.prod_cons]
      rfl

variable {S}

/-- **The operator of the staircase** over a closed surface is the operator of the cylinder. -/
theorem map_stair [IsEmpty ι] [Fintype ι]
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    {Q : Set (Fin 4 → Fin (collapseCount (∅ : Finset (Fin n))))}
    (R : RelativeComplex S S (collapsePre ∅ K) Q) (hs : R.source = bottomCopy ∅)
    (ht : R.target = topCopy ∅) : R.map k Y r D = S.projector k Y ⟨r.1, r.2.1⟩ := by
  classical
  have hc : DiscsIn S ∅ := isEmptyElim
  have hE : SurfaceEnds.ofRelative R = stairEnds S hc := by
    have hext : ∀ E E' : SurfaceEnds S (collapsePre ∅ K),
        E.first = E'.first → E.second = E'.second → E = E' := by
      rintro ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ rfl rfl
      rfl
    exact hext _ _ hs ht
  have hQ : ∀ E : SurfaceEnds S (collapsePre ∅ K),
      E.stateSum k Q Y ⟨r.1, r.2.1⟩ D = E.stateSum k (stairSigns ∅ K P) Y ⟨r.1, r.2.1⟩ D := by
    intro E
    simp only [SurfaceEnds.stateSum, SurfaceEnds.weight, StateSum.Model.tetrahedronWeight,
      Set.mem_compl_iff, toFun_mem_iff_stairSigns R hs ht]
  obtain ⟨l, hl, hl', h⟩ := exists_stateSum_stair_eq S k Y ⟨r.1, r.2.1⟩ D ∅ hc
  rw [← SurfaceEnds.stateSum_ofRelative k Q Y D R r, hQ, hE, h]
  exact list_prod_vertexOperator k S.toMap S.orientation S.base ⟨r.1, r.2.1⟩ hdim (S.colours Y) l hl
    fun p => (hl' p).2 (Finset.notMem_empty p)

variable [CharZero k]

/-- Without discs the operator of the cylinder over a triangulated surface is the state sum of the
cylinder over its combinatorial map. -/
theorem DiscClosure.spaceEquiv_comp_projector [IsEmpty ι] (S : DiscClosure K P v) :
    (S.spaceEquiv k Y).toLinearMap ∘ₗ S.projector k Y r =
      weightedCylinderSum k S.toMap S.orientation S.base.1 r.1 ∘ₗ
        (S.spaceEquiv k Y).toLinearMap := by
  classical
  refine comp_cylinderOperator_of_eq_none k S.toMap S.orientation S.base
    (by rintro (t | j); exacts [rfl, isEmptyElim j]) r _ fun l x => ?_
  refine (S.spaceEquiv_include k Y l _).trans (congrArg (labelIncl k C _ _ _ l)
    ((PiTensorProduct.congr_tprod _ x).trans (congrArg _ (funext fun f => ?_))))
  obtain t | j := f
  exacts [(Category.comp_id _).symm, isEmptyElim j]

/-- **The operator of the staircase** between the two copies of a closed triangulated surface is the
state sum of the cylinder with the product decomposition. -/
theorem isOperator_stair [IsEmpty ι]
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i})
    (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})
    {Q : Set (Fin 4 → Fin (collapseCount (∅ : Finset (Fin n))))}
    (R : RelativeComplex S S (collapsePre ∅ K) Q) (hs : R.source = bottomCopy ∅)
    (ht : R.target = topCopy ∅) :
    R.toCobordism.IsOperator k r Dg (cylinderStateSum k S.toMap S.orientation S.base r) := by
  have := Fintype.ofIsEmpty (α := ι)
  have key : ∀ r' : {r : SimpleClass C → k //
      (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
        (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1},
      R.toCobordism.IsOperator k ⟨r'.1, r'.2.1, r'.2.2.1⟩ Dg
        (cylinderStateSum k S.toMap S.orientation S.base ⟨r'.1, r'.2.1, r'.2.2.1⟩) := fun r' => by
    have h := R.spaceEquiv_comp_map k isEmptyElim r' Dg
    rw [map_stair k isEmptyElim _ (PivotalCategoryB.categoryDim_out_ne_zero k) r' R hs ht,
      S.spaceEquiv_comp_projector k isEmptyElim] at h
    exact ⟨_, _, R.restricts_toCobordism,
      (LinearMap.cancel_right (S.spaceEquiv k isEmptyElim).surjective).1 h⟩
  have h1 : r.1 (SimpleClass.unit k C) ^ 2 = 1 := by
    obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
    rw [sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 _), PivotalCategoryB.scalarDim_eq_of_iso k e]
    exact PivotalCategoryB.scalarDim_unit k (IsFusion.unit_end (k := k) (C := C))
  obtain h1 | h1 := sq_eq_one_iff.1 h1
  · exact key ⟨r.1, r.2.1, r.2.2, h1⟩
  · have h := key ⟨-r.1, fun i => (congrArg (· • 𝟙 (𝟙_ C)) (neg_sq _)).trans (r.2.1 i),
      fun i => congrArg Neg.neg (r.2.2 i), (congrArg Neg.neg h1).trans (neg_neg 1)⟩
    have hr : weightedCylinderSum k (C := C) S.toMap S.orientation S.base.1 (-r.1) =
        weightedCylinderSum k S.toMap S.orientation S.base.1 r.1 := by
      simp only [weightedCylinderSum, Pi.neg_apply, neg_mul_neg]
      rfl
    exact CombinatorialCobordism.IsOperator.neg (r' := r) (neg_neg r.1).symm ⟨_, rfl⟩
      ((congrArg (R.toCobordism.IsOperator k _ Dg) hr).mp h)

end TuraevViro
