import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscShrinking
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscSpaceLanding
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FamilyBoxesPointTuples
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.OpenTupleUnion
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.UnitedPieces
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.DirectedUnion

/-!
# Inclusions of boxes with the same index, ends on the bounds allowed

Cut boxes are exhausted by interior boxes with the same index, and an inclusion of interior boxes
with the same index induces weak equivalences of the spaces of discs in the united pieces. So
does the inclusion of interior boxes into any cut boxes with the same index.

## Main results

* `Canon.Bordism.CutBoxes.exists_interior_between`
* `Canon.Bordism.CutBoxes.isWeakEquivalence_centresIn_piecesUnion`
* `Canon.Bordism.CutBoxes.isWeakEquivalence_landing_piecesUnion`
-/

open CategoryTheory Opposite Set Simplicial TopologicalSpace

namespace Canon

section Square

variable {W : SSet.{0}} {A B C D : W.Subcomplex} {hAB : A ≤ B} {hCD : C ≤ D} {hAC : A ≤ C}
  {hBD : B ≤ D} (hAC' : IsWeakEquivalence (Subfunctor.homOfLe hAC))
  (hBD' : IsWeakEquivalence (Subfunctor.homOfLe hBD))

include hAC' hBD'

/-- In a square of inclusions of subcomplexes with weak equivalences for vertical sides, the lower
side is a weak equivalence if the upper one is. -/
theorem isWeakEquivalence_homOfLe_lower (h : IsWeakEquivalence (Subfunctor.homOfLe hAB)) :
    IsWeakEquivalence (Subfunctor.homOfLe hCD) := by
  refine (IsWeakEquivalence.comp_iff_right hAC').1 ?_
  rw [show Subfunctor.homOfLe hAC ≫ Subfunctor.homOfLe hCD =
    Subfunctor.homOfLe hAB ≫ Subfunctor.homOfLe hBD from rfl]
  exact h.comp hBD'

/-- In a square of inclusions of subcomplexes with weak equivalences for vertical sides, the upper
side is a weak equivalence if the lower one is. -/
theorem isWeakEquivalence_homOfLe_upper (h : IsWeakEquivalence (Subfunctor.homOfLe hCD)) :
    IsWeakEquivalence (Subfunctor.homOfLe hAB) := by
  refine (IsWeakEquivalence.comp_iff_left hBD').1 ?_
  rw [show Subfunctor.homOfLe hAB ≫ Subfunctor.homOfLe hBD =
    Subfunctor.homOfLe hAC ≫ Subfunctor.homOfLe hCD from rfl]
  exact hAC'.comp h

end Square

namespace Bordism.CutBoxes

variable {n : ℕ} {k : MultiSimplex n} {I : IntervalGrid (fun i ↦ (k i).len) 0}

/-- Between interior boxes and cut boxes with the same index there are interior boxes coming as
close to the cut boxes as wanted. -/
theorem exists_interior_between {X Y : CutBoxes k I} (hX : IsInterior X) (f : X ⟶ Y)
    [IsIso f.1] {ε : ℝ} (hε : 0 < ε) :
    ∃ (Z : CutBoxes k I) (g : X ⟶ Z) (h : Z ⟶ Y), IsInterior Z ∧ IsIso g.1 ∧ IsIso h.1 ∧
      ∀ β' (t : Fin n → ℝ),
        (∀ i, t i ∈ Ioo (Y.left i (finPiFinEquiv.symm β' i) + ε)
          (Y.right i (finPiFinEquiv.symm β' i) - ε)) → ∃ β, t ∈ Z.box β := by
  obtain ⟨index', over', left', right', hlr', hl', hr', hord'⟩ := Y
  obtain ⟨θ, hθ⟩ := f
  have hiso : ∀ i, IsIso (θ i) := fun i ↦
    ⟨⟨inv θ i, congrFun (IsIso.hom_inv_id θ) i, congrFun (IsIso.inv_hom_id θ) i⟩⟩
  obtain rfl : index' = X.index :=
    funext fun i ↦ SimplexCategory.skeletal ⟨@asIso _ _ _ _ (θ i) (hiso i)⟩
  obtain rfl : θ = 𝟙 X.index :=
    funext fun i ↦ @SimplexCategory.eq_id_of_isIso _ (θ i) (hiso i)
  obtain ⟨hover, hnest⟩ := hθ
  obtain rfl : over' = X.over := hover.symm.trans (Category.id_comp _)
  obtain ⟨hXl, hXr, hXgap⟩ := hX
  have hsub : ∀ i e, left' i e ≤ X.left i e ∧ X.right i e ≤ right' i e := fun i e ↦
    hnest i e e ⟨le_rfl, Nat.lt_succ_self _⟩
  let Z : CutBoxes k I :=
    { index := X.index
      over := X.over
      left := fun i e ↦ min (X.left i e) (left' i e + ε)
      right := fun i e ↦ max (X.right i e) (right' i e - ε)
      left_lt_right := fun i e ↦
        (min_le_left _ _).trans_lt ((X.left_lt_right i e).trans_le (le_max_left _ _))
      left_mem := fun i e ↦
        ⟨le_min (X.left_mem i e).1 ((hl' i e).1.trans (le_add_of_nonneg_right hε.le)),
          (min_le_left _ _).trans_lt (X.left_mem i e).2⟩
      right_mem := fun i e ↦
        ⟨(X.right_mem i e).1.trans_le (le_max_left _ _),
          max_le (X.right_mem i e).2 ((sub_le_self _ hε.le).trans (hr' i e).2)⟩
      ordered := fun i e e' he ↦ max_le
        (le_min (hXgap i e e' he).le
          ((hsub i e).2.trans ((hord' i e e' he).trans (le_add_of_nonneg_right hε.le))))
        (le_min ((sub_le_self _ hε.le).trans ((hord' i e e' he).trans (hsub i e').1))
          ((sub_le_self _ hε.le).trans ((hord' i e e' he).trans
            (le_add_of_nonneg_right hε.le)))) }
  have hcov : ∀ i (γ e : Fin (X.index i).len), SegalGamma.Covers ((𝟙 X.index : _ ⟶ _) i) γ e →
      γ = e := fun i γ e h ↦ h.unique ⟨le_rfl, Nat.lt_succ_self _⟩
  refine ⟨Z, ⟨𝟙 X.index, Category.id_comp _, fun i e γ h ↦ ?_⟩,
    ⟨𝟙 X.index, Category.id_comp _, fun i e γ h ↦ ?_⟩, ⟨fun i e ↦ ?_, fun i e ↦ ?_,
      fun i e e' he ↦ ?_⟩, (inferInstance : IsIso (𝟙 X.index)),
    (inferInstance : IsIso (𝟙 X.index)), fun β' t ht ↦ ⟨β', fun i ↦ ?_⟩⟩
  · obtain rfl := hcov i γ e h
    exact ⟨min_le_left _ _, le_max_left _ _⟩
  · obtain rfl := hcov i γ e h
    exact ⟨le_min (hsub i γ).1 (le_add_of_nonneg_right hε.le),
      max_le (hsub i γ).2 (sub_le_self _ hε.le)⟩
  · exact lt_min (hXl i e) ((hl' i e).1.trans_lt (lt_add_of_pos_right _ hε))
  · exact max_lt (hXr i e) ((sub_lt_self _ hε).trans_le (hr' i e).2)
  · refine max_lt (lt_min (hXgap i e e' he) ?_) (lt_min ?_ ?_)
    · exact ((hsub i e).2.trans (hord' i e e' he)).trans_lt (lt_add_of_pos_right _ hε)
    · exact (sub_lt_self _ hε).trans_le ((hord' i e e' he).trans (hsub i e').1)
    · exact (sub_lt_self _ hε).trans_le
        ((hord' i e e' he).trans (le_add_of_nonneg_right hε.le))
  · exact ⟨(min_le_right _ _).trans_lt (ht i).1, (ht i).2.trans_le (le_max_right _ _)⟩

/-- A map of disc spaces between equal members along equal maps is as much a weak equivalence. -/
theorem isWeakEquivalence_discSpaceMap_of_eq {a c : SimplexCategory} {g g' : a ⟶ c}
    {T S : FramedMember n a} {T' S' : FramedMember n c} {h : T.IsOpenPart g T'} {X : SegalGamma}
    (hw : IsWeakEquivalence (FramedMember.discSpaceMap h X)) (h' : S.IsOpenPart g' S')
    (hT : T = S) (hT' : T' = S') (hg : g = g') :
    IsWeakEquivalence (FramedMember.discSpaceMap h' X) := by
  subst hT hT' hg
  exact hw

variable
  (b : StructuredFamily (framingStructure n) (SegalGamma.mk 1).card (fun i ↦ (k i).len)
    (SimplexCategory.mk 0))

/-- The union of the pieces of the framed manifold over cut boxes. -/
noncomputable abbrev piecesUnion (X : CutBoxes k b.family.intervals) :
    Opens (b.family.isBordismFamily_total.thickenedManifold b.str).carrier :=
  OpenTuple.union ((pieces (b.family.isBordismFamily_total.thickenedManifold b.str) k
    b.family.intervals).obj X)

variable {b}

theorem mem_piecesUnion {X : CutBoxes k b.family.intervals}
    {p : (b.family.isBordismFamily_total.thickenedManifold b.str).carrier} :
    p ∈ piecesUnion b X ↔ ∃ β, p.1.2 ∈ X.box β :=
  Opens.mem_iSup

/-- Maps of boxes with invertible maps of indices enlarge the unions of pieces. -/
theorem piecesUnion_mono {X Y : CutBoxes k b.family.intervals} (f : X ⟶ Y) [IsIso f.1] :
    piecesUnion b X ≤ piecesUnion b Y := by
  intro p hp
  obtain ⟨β, hβ⟩ := mem_piecesUnion.1 hp
  obtain ⟨γ, hγ⟩ : ∃ γ, (SegalGamma.ofSimplicesHom f.1).toFun β = some γ := by
    refine Option.ne_none_iff_exists'.1 fun h ↦ ?_
    have := congrArg (fun g ↦ g.toFun β)
      (IsIso.hom_inv_id ((SegalGamma.ofSimplices n).map f.1.op))
    change ((SegalGamma.ofSimplicesHom f.1).toFun _).bind _ = some _ at this
    rw [h] at this
    cases this
  exact mem_piecesUnion.2 ⟨γ, ((pieces (b.family.isBordismFamily_total.thickenedManifold b.str) k
    b.family.intervals).map f).2.1 β γ hγ hβ⟩

/-- The united pieces over interior cut boxes are the member of the union of the pieces. -/
theorem unitedMember_toFamilyBoxes
    (X : (IsInterior (k := k) (I := b.family.intervals)).FullSubcategory) :
    FamilyBoxes.unitedMember b (𝟙 (SegalGamma.mk 1))
        ((toFamilyBoxes k b.family.intervals).obj X) =
      (b.family.isBordismFamily_total.thickenedManifold b.str).openMember
        (piecesUnion b X.obj) := by
  have key : ∀ {T T' : FramedMember n (SimplexCategory.mk 0)}, T.carrier = T'.carrier →
      HEq T.framing T'.framing → T = T' := by
    rintro ⟨c, _, ψ⟩ ⟨c', _, ψ'⟩ (rfl : c = c') h
    obtain rfl := eq_of_heq h
    rfl
  have hcar : (⋃ β, FamilyBoxes.member b.family (𝟙 (SegalGamma.mk 1))
        ((toFamilyBoxes k b.family.intervals).obj X) β) =
      (b.family.isBordismFamily_total.thickenedManifold b.str).overPoint
        (piecesUnion b X.obj) := by
    ext p
    simp only [mem_iUnion]
    constructor
    · rintro ⟨β, hβ⟩
      exact (b.family.isBordismFamily_total.thickenedManifold b.str).overPoint_mono _
        (le_iSup ((pieces (b.family.isBordismFamily_total.thickenedManifold b.str) k
          b.family.intervals).obj X.obj).member _)
            ((Set.ext_iff.1 (member_toFamilyBoxes b X β) p).1 hβ)
    · rintro ⟨v, ⟨q, hq, rfl⟩, e⟩
      obtain ⟨β, hβ⟩ := mem_piecesUnion.1 hq
      exact ⟨Fin.cast (Nat.one_mul _).symm β,
        (Set.ext_iff.1 (member_toFamilyBoxes b X _) p).2 ⟨q.1, ⟨q, hβ, rfl⟩, e⟩⟩
  refine key hcar (Framing.heq_of_vec_eq hcar fun p hp hp' ↦ funext fun i ↦ ?_)
  refine Eq.trans ?_ (b.family.isBordismFamily_total.inclLinear_vec b.str _ i).symm
  refine congrArg (fun q ↦ b.str.vec q i) (Subtype.ext (Prod.ext ?_ ?_))
  · exact (FramedSubmanifold.inclLinear_underPoint _ _ ⟨p, hp'⟩).symm
  · exact eq_point₀ _

/-- An inclusion of interior boxes with the same index gives a weak equivalence of the discs
landing in the unions of their pieces. -/
theorem isWeakEquivalence_landing_of_isInterior {X Y : CutBoxes k b.family.intervals}
    (hX : IsInterior X) (hY : IsInterior Y) (f : X ⟶ Y) [IsIso f.1] (j : ℕ) :
    IsWeakEquivalence (Subfunctor.homOfLe (FramedEmbeddingFamily.landing_mono
      (M := b.family.isBordismFamily_total.thickenedManifold b.str) (k := j)
      (piecesUnion_mono f : (piecesUnion b X : Set _) ⊆ piecesUnion b Y))) := by
  let X' : (IsInterior (k := k) (I := b.family.intervals)).FullSubcategory := ⟨X, hX⟩
  let Y' : (IsInterior (k := k) (I := b.family.intervals)).FullSubcategory := ⟨Y, hY⟩
  let u : X' ⟶ Y' := ObjectProperty.homMk f
  have : IsIso ((toFamilyBoxes k b.family.intervals).map u).index := ‹IsIso f.1›
  let M := b.family.isBordismFamily_total.thickenedManifold b.str
  have hw : IsWeakEquivalence (FramedMember.discSpaceMap
      (M.openMember_isOpenPart (piecesUnion_mono f)) (SegalGamma.mk j)) :=
    isWeakEquivalence_discSpaceMap_of_eq
      (FamilyBoxes.isWeakEquivalence_discSpaceMap_united b (𝟙 _)
        ((toFamilyBoxes k b.family.intervals).map u) j)
      _ (unitedMember_toFamilyBoxes X') (unitedMember_toFamilyBoxes Y') rfl
  refine (IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso
    (FramedSubmanifold.discSpaceIsoLanding j _ (piecesUnion b X)).hom)).1 ?_
  rw [FramedSubmanifold.discSpaceIsoLanding_naturality (piecesUnion_mono f)]
  exact hw.comp (IsWeakEquivalence.of_isIso _)

/-- An inclusion of interior boxes with the same index gives a weak equivalence of the discs with
centres in the unions of their pieces. -/
theorem isWeakEquivalence_centresIn_of_isInterior {X Y : CutBoxes k b.family.intervals}
    (hX : IsInterior X) (hY : IsInterior Y) (f : X ⟶ Y) [IsIso f.1] (j : ℕ) :
    IsWeakEquivalence (Subfunctor.homOfLe (FramedEmbeddingFamily.centresIn_mono
      (M := b.family.isBordismFamily_total.thickenedManifold b.str) (k := j)
      (piecesUnion_mono f : (piecesUnion b X : Set _) ⊆ piecesUnion b Y))) :=
  isWeakEquivalence_homOfLe_lower
    (FramedEmbeddingFamily.isWeakEquivalence_landing_centresIn _ j (piecesUnion b X).isOpen)
    (FramedEmbeddingFamily.isWeakEquivalence_landing_centresIn _ j (piecesUnion b Y).isOpen)
    (isWeakEquivalence_landing_of_isInterior hX hY f j)

/-- An inclusion of interior boxes into cut boxes with the same index gives a weak equivalence of
the discs with centres in the unions of their pieces. -/
theorem isWeakEquivalence_centresIn_piecesUnion {X Y : CutBoxes k b.family.intervals}
    (hX : IsInterior X) (f : X ⟶ Y) [IsIso f.1] (j : ℕ) :
    IsWeakEquivalence (Subfunctor.homOfLe (FramedEmbeddingFamily.centresIn_mono
      (M := b.family.isBordismFamily_total.thickenedManifold b.str) (k := j)
      (piecesUnion_mono f : (piecesUnion b X : Set _) ⊆ piecesUnion b Y))) := by
  refine isWeakEquivalence_homOfLe_of_stages _ fun l t ↦ ?_
  let M := b.family.isBordismFamily_total.thickenedManifold b.str
  let U : ℕ → Set M.carrier := fun m ↦ {p | ∃ β', ∀ i,
    p.1.2 i ∈ Ioo (Y.left i (finPiFinEquiv.symm β' i) + 1 / (m + 1))
      (Y.right i (finPiFinEquiv.symm β' i) - 1 / (m + 1))}
  have hU : ∀ m, IsOpen (U m) := fun m ↦ by
    simp only [U, Set.ofPred_exists, Set.ofPred_forall]
    exact isOpen_iUnion fun β' ↦ isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))
  let K : Set M.carrier := ⋃ i, range fun s ↦ t.1.toFun i (FramedEmbeddingFamily.centre n) s
  have hK : IsCompact K := isCompact_iUnion fun i ↦ isCompact_range
    ((t.1.continuous_toFun i).comp (continuous_const.prodMk continuous_id))
  have hKY : K ⊆ ⋃ m, U m := by
    rintro p hp
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨β, hβ⟩ := mem_piecesUnion.1 (t.2 i s)
    have hev : ∀ᶠ m : ℕ in Filter.atTop, ∀ i', (t.1.toFun i (FramedEmbeddingFamily.centre n) s).1.2
        i' ∈ Ioo (Y.left i' (finPiFinEquiv.symm β i') + 1 / ((m : ℝ) + 1))
          (Y.right i' (finPiFinEquiv.symm β i') - 1 / ((m : ℝ) + 1)) :=
      Filter.eventually_all.2 fun i' ↦
        ((tendsto_one_div_add_atTop_nhds_zero_nat.const_add _).eventually_lt_const
          (by simpa using (hβ i').1)).and
        ((tendsto_one_div_add_atTop_nhds_zero_nat.const_sub _).eventually_const_lt
          (by simpa using (hβ i').2))
    obtain ⟨m, hm⟩ := hev.exists
    exact mem_iUnion.2 ⟨m, β, hm⟩
  have hmono : Monotone U := fun m m' h p ⟨β', hp⟩ ↦ ⟨β', fun i ↦ by
    have := Nat.one_div_le_one_div (α := ℝ) h
    exact ⟨by linarith [(hp i).1], by linarith [(hp i).2]⟩⟩
  obtain ⟨m, hm⟩ := hK.elim_directed_cover U hU hKY (hmono.directed_le)
  obtain ⟨Z, g, h, hZ, _, _, hcov⟩ := exists_interior_between hX f
    (one_div_pos.2 (by positivity : (0 : ℝ) < m + 1))
  refine ⟨_, FramedEmbeddingFamily.centresIn_mono (piecesUnion_mono g),
    FramedEmbeddingFamily.centresIn_mono (piecesUnion_mono h), fun i s ↦ ?_, inferInstance,
    isWeakEquivalence_centresIn_of_isInterior hX hZ g j⟩
  obtain ⟨β', hβ'⟩ := hm (mem_iUnion.2 ⟨i, mem_range_self s⟩)
  exact mem_piecesUnion.2 (hcov β' _ hβ')

/-- An inclusion of interior boxes into cut boxes with the same index gives a weak equivalence of
the discs landing in the unions of their pieces. -/
theorem isWeakEquivalence_landing_piecesUnion {X Y : CutBoxes k b.family.intervals}
    (hX : IsInterior X) (f : X ⟶ Y) [IsIso f.1] (j : ℕ) :
    IsWeakEquivalence (Subfunctor.homOfLe (FramedEmbeddingFamily.landing_mono
      (M := b.family.isBordismFamily_total.thickenedManifold b.str) (k := j)
      (piecesUnion_mono f : (piecesUnion b X : Set _) ⊆ piecesUnion b Y))) :=
  isWeakEquivalence_homOfLe_upper
    (FramedEmbeddingFamily.isWeakEquivalence_landing_centresIn _ j (piecesUnion b X).isOpen)
    (FramedEmbeddingFamily.isWeakEquivalence_landing_centresIn _ j (piecesUnion b Y).isOpen)
    (isWeakEquivalence_centresIn_piecesUnion hX f j)

end Bordism.CutBoxes

end Canon
