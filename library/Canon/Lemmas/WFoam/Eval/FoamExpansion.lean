import Canon.Lemmas.WFoam.Eval.StandardFamily

/-!
# The expansion of a conjugate pair

The value with `V` at every vertex and `C` at every cap commutes with the operations of
`WFoamB.capFreeWenjugationPositiveDiscOperations`, given the unzips, and with all operations when
`C` is its own conjugate. It is an expansion for every projection of arrow diagrams onto the
associated graded structure that sends an arrow diagram to its resolution.

## Main results

* `WFoamB.ArrowSpace.IsValueFamily.isAExpansion_foamValue`,
  `WFoamB.ArrowSpace.IsConjugatePair.isHomomorphicExpansionOn`,
  `WFoamB.ArrowSpace.IsConjugatePair.isHomomorphicExpansionO`.
-/

namespace WFoamB

open Diagram AlgStructure

/-- A valid arrow diagram without wens gives combinations of foams on its skeleton. -/
def IsHomomorphicExpansion.arrowGenOfWenFree {m : ℕ} {α : oSkeletonSig.Kind} {d : Diagram Unit}
    (hd : d.Valid) (hm : d.chords.length = m) (hw : d.WenFree)
    (hs : ArrowSpace.IsOnSkeleton true α d) :
    ArrowGen ORel ofoamAux (fun g => foamGen (Sum.inl g)) m α.1 :=
  ⟨d, hd, hm, fun S => by
    have hd' : (d.mapChords fun _ => true).Valid := by
      refine ⟨hd.1, ?_⟩
      rw [show (d.mapChords fun _ => true).chords.length = d.chords.length from
        List.length_map _]
      exact hd.2
    have e : resolve d S = resolve d (S ∩ Finset.range d.chords.length) := by
      unfold resolve
      congr 1
      exact List.filter_congr fun c hc => by simp [List.mem_range.1 hc]
    rw [e, resolve_eq_kept hd' Finset.inter_subset_right]
    refine ⟨isGenerated_classOf_wTFo (hd'.kept _) (isFoamData_wTFo.adm_kept _ _ hw), ?_⟩
    refine (skeleton_classOf_kept (M := ORel) (u := ofoamAux) hd' _).trans ?_
    exact hs⟩

namespace ArrowSpace

open ArrowAlgebra

variable {K : Type*} [Field K]

/-- The value is an expansion for every projection that sends an arrow diagram to the class of
its resolution. -/
theorem IsValueFamily.isAExpansion_foamValue {𝒳 : Set (BoxValues K)} (h : IsValueFamily 𝒳)
    {X : BoxValues K} (hX : X ∈ 𝒳)
    (h0 : ∀ s, GradedCompletion.component (degreePart K 2) 0 (X.crossing s) = 1)
    (h1 : GradedCompletion.component (degreePart K 2) 1 (X.crossing true) =
      ArrowAlgebra.of K (StrandDiagram.arrow 0 1))
    (hV : ∀ v t b c, GradedCompletion.component (degreePart K 2) 0 (X.vertex v t b c) = 1)
    (hC : ∀ w, GradedCompletion.component (degreePart K 1) 0 (X.cap w) = 1)
    (π : ∀ m α, ArrowSpace K true α m →ₗ[K] wTFo.GradPiece K m α)
    (hπ : ∀ m α (g : IsHomomorphicExpansion.ArrowGen ORel ofoamAux
          (fun g => foamGen (Sum.inl g)) m α.1)
        (hg : ArrowSpace.of K true g.1 ∈ ArrowSpace.part K true α m),
      ∃ h : IsHomomorphicExpansion.resolution ORel ofoamAux
          (fun g => foamGen (Sum.inl g)) K m α.1 g ∈ wTFo.augSubmodule K m α,
        π m α (⟨ArrowSpace.of K true g.1, hg⟩ : ArrowSpace K true α m) =
          wTFo.gradMk K m α ⟨_, h⟩)
    (hsurj : ∀ m α, Function.Surjective (π m α)) :
    IsAExpansion wTFo K π (foamValue X) := by
  refine ⟨hsurj, fun m α f => ⟨fun j hj => h.extend_foamValue_eq_zero hX h0 f hj, fun a ha => ?_⟩⟩
  let L : (wTFo.Obj α →₀ K) →ₗ[K] ArrowSpace K true α m :=
    Finsupp.linearCombination K fun x => foamValue X α x m
  have hL : ∀ p, wTFo.extend K (foamValue X) α p m = L p := fun p =>
    (Finsupp.linearCombination_apply K p).symm
  suffices key : ∃ q : wTFo.augSubmodule K m α,
      π m α a = wTFo.gradMk K m α q ∧ L q.1 = a by
    obtain ⟨q, hq, hqa⟩ := key
    have h2 : f.1 - q.1 ∈ wTFo.augSubmodule K (m + 1) α := by
      have := (Submodule.Quotient.eq _).1 (ha.symm.trans hq)
      exact this
    have h3 : L (f.1 - q.1) = 0 := by
      rw [← hL]
      exact h.extend_foamValue_eq_zero hX h0 ⟨_, h2⟩ (Nat.lt_succ_self m)
    rw [map_sub, sub_eq_zero, hqa] at h3
    exact (hL f.1).trans h3
  obtain ⟨y, hy, hys⟩ := exists_wenFree_of_mem_part_true K α m a.2
  clear ha
  have hmem : ∀ d ∈ y.support, of K true d ∈ part K true α m := fun d hd => by
    obtain ⟨hv, hm, hw, hs⟩ := hys d hd
    rw [← hm]
    exact (onPart_of_valid hv (Or.inr hw)).mem_part hs
  let P : Submodule K (ArrowSpace K true α m) :=
    { carrier := {b | ∃ q : wTFo.augSubmodule K m α,
        π m α b = wTFo.gradMk K m α q ∧ L q.1 = b}
      zero_mem' := ⟨0, by rw [map_zero, map_zero], map_zero L⟩
      add_mem' := by
        rintro b b' ⟨q, hq, hqb⟩ ⟨q', hq', hqb'⟩
        exact ⟨q + q', by rw [map_add, map_add, hq, hq'],
          (map_add L _ _).trans (congrArg₂ (· + ·) hqb hqb')⟩
      smul_mem' := by
        rintro c b ⟨q, hq, hqb⟩
        exact ⟨c • q, by rw [map_smul, map_smul, hq], (map_smul L c _).trans (congrArg _ hqb)⟩ }
  have hgen : ∀ d : y.support, (⟨of K true d.1, hmem d.1 d.2⟩ : ArrowSpace K true α m) ∈ P := by
    rintro ⟨d, hd⟩
    obtain ⟨hv, hm, hw, hs⟩ := hys d hd
    let g := IsHomomorphicExpansion.arrowGenOfWenFree hv hm hw hs
    obtain ⟨hr, hπr⟩ := hπ m α g (hmem d hd)
    exact ⟨⟨_, hr⟩, hπr, Subtype.ext ((congrArg Subtype.val (hL _)).symm.trans
      (h.extend_foamValue_resolution hX (h0 true) h1 hV hC g hw))⟩
  have hsum : a = ∑ d : y.support, y d.1 • (⟨of K true d.1, hmem d.1 d.2⟩ :
      ArrowSpace K true α m) := by
    refine Subtype.ext ?_
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    rw [← hy, Finset.sum_coe_sort y.support fun d => y d • of K true d]
    conv_lhs => rw [← y.sum_single]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [of, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsum]
  exact Submodule.sum_mem P fun d _ => Submodule.smul_mem P _ (hgen d)

variable [CharZero K] {V V₁ : Series K 2} {C : Series K 1}

/-- The vertex boxes of the constant family start with the empty diagram. -/
theorem IsConjugatePair.component_zero_vertex (h : IsConjugatePair V V₁ C) (v : ℕ) (t b c : Bool) :
    GradedCompletion.component (degreePart K 2) 0
      ((BoxValues.standard (fun _ => V) C).vertex v t b c) = 1 := by
  refine component_zero_switchSeries _ ?_
  split_ifs
  · exact h.vertex.component_zero
  · rw [component_tailSignSeries, h.vertex.component_zero, map_one]

/-- The term with one arrow of a positive crossing. -/
theorem component_one_crossingSeries :
    GradedCompletion.component (degreePart K 2) 1 (crossingSeries K true) =
      ArrowAlgebra.of K (StrandDiagram.arrow 0 1) := by
  rw [component_crossingSeries]
  simp

/-- The constant boxes are group-like, so their values are. -/
theorem IsConjugatePair.isGroupLike_foamValue (h : IsConjugatePair V V₁ C)
    (hF : IsValueFamily (standardFamily V V₁ C)) (hV : StrandWords.IsGroupLike V)
    (hC : StrandWords.IsGroupLike C) (α : oSkeletonSig.Kind) (x : wTFo.Obj α) :
    IsGroupLike K true (foamValue (BoxValues.standard (fun _ => V) C) α x) := by
  refine hF.isGroupLike_foamValue standard_mem_standardFamily isGroupLike_crossingSeries
    (fun _ => GradedCompletion.component_zero_exp _) (fun v t b c => ?_)
    (fun v t b c => h.component_zero_vertex v t b c) (fun w => hC.switchSeries _)
    (fun w => component_zero_switchSeries _ h.cap.component_zero) α x
  refine StrandWords.IsGroupLike.switchSeries ?_ _
  split_ifs
  exacts [hV, hV.tailSignSeries _]

/-- The value commutes with the wiring diagrams, switches, deletions, with unzips where the
values of diagrams without wens do, and with wenjugation where there are no caps or where `C`
is its own conjugate. -/
theorem IsValueFamily.foamValue_standard_op (hF : IsValueFamily (standardFamily V V₁ C))
    (β : oSkeletonSig.Op)
    (hu : ∀ ε s, β = Sum.inr (Sum.inl (Sum.inr (Sum.inl ε)), s) → ∀ d : Diagram Bool,
      d.Valid → d.WenFree → IsOnSkeleton true s d.skeleton →
        value K true (BoxValues.standard (fun _ => V) C) (unzipAt ε d) = fun m =>
          ArrowSpace.aux K true (Sum.inl (Sum.inr (Sum.inl ε)))
            (value K true (BoxValues.standard (fun _ => V) C) d m))
    (hw : ∀ s, β = Sum.inr (Sum.inr (), s) →
      IsCapFree s ∨ tailSignSeries K (fun _ => true) C = C)
    (a : ∀ i : Fin (oSkeletonSig.dom β).length, wTFo.Obj ((oSkeletonSig.dom β).get i)) :
    foamValue (BoxValues.standard (fun _ => V) C) (oSkeletonSig.cod β) (wTFo.op β a) =
      (Aswo K).op β fun i => foamValue (BoxValues.standard (fun _ => V) C) _ (a i) := by
  have hX := standard_mem_standardFamily (V := V) (V₁ := V₁) (C := C)
  rcases β with D | ⟨i, s⟩
  · exact hF.foamValue_wire hX (fun k => BoxValues.shift_standard (fun _ => V) C k) D a
  · refine hF.foamValue_aux hX (i, s) (fun d hd hwf hs => ?_) a
    rcases i with (ε | ε | ε) | u
    · exact value_switchEdge K true (fun _ => V) C hd ε
    · exact hu ε s rfl d hd hwf hs
    · exact value_delete K true (fun _ => V) C hd ε
    · refine (value_wenjugate K true (fun _ => V) C hd).trans (funext fun m => ?_)
      rcases hw s rfl with hcap | hC
      · rw [value_standard_congr_cap K true (fun _ => V) _ C
          (caps_eq_zero_of_isCapFree hcap hd hs)]
      · rw [hC]

/-- **The value of a conjugate pair is an expansion homomorphic for the operations other than
wenjugation with caps and disc unzip at negative vertices.** -/
theorem IsConjugatePair.isHomomorphicExpansionOn (h : IsConjugatePair V V₁ C)
    (hF : IsValueFamily (standardFamily V V₁ C))
    (hu : ∀ (ε : End) (d : Diagram Bool), d.Valid → d.WenFree →
      (∀ v c w, ε = End.leg v 0 → d.vertices.getD v true = false →
        (End.leg v 0, w, End.cap c) ∉ d.strands ∧ (End.cap c, w, End.leg v 0) ∉ d.strands) →
      value K true (BoxValues.standard (fun _ => V) C) (unzipAt ε d) = fun m =>
        aux K true (Sum.inl (Sum.inr (Sum.inl ε)))
          (value K true (BoxValues.standard (fun _ => V) C) d m))
    (hπ : ∃ π : ∀ m α, ArrowSpace K true α m →ₗ[K] wTFo.GradPiece K m α,
      (∀ m α (g : IsHomomorphicExpansion.ArrowGen ORel ofoamAux
          (fun g => foamGen (Sum.inl g)) m α.1)
        (hg : ArrowSpace.of K true g.1 ∈ ArrowSpace.part K true α m),
      ∃ h : IsHomomorphicExpansion.resolution ORel ofoamAux
          (fun g => foamGen (Sum.inl g)) K m α.1 g ∈ wTFo.augSubmodule K m α,
        π m α (⟨ArrowSpace.of K true g.1, hg⟩ : ArrowSpace K true α m) =
          wTFo.gradMk K m α ⟨_, h⟩) ∧ ∀ m α, Function.Surjective (π m α)) :
    IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations
      (foamValue (BoxValues.standard (fun _ => V) C)) := by
  obtain ⟨π, hres, hsurj⟩ := hπ
  refine ⟨⟨π, hres, hF.isAExpansion_foamValue standard_mem_standardFamily
    (fun _ => GradedCompletion.component_zero_exp _) component_one_crossingSeries
    h.component_zero_vertex (fun w => component_zero_switchSeries _ h.cap.component_zero)
    π hres hsurj⟩, fun β a hβ => hF.foamValue_standard_op β (fun ε s e d hd hw hs => ?_)
      (fun s e => Or.inl (hβ.1 s e)) a⟩
  refine hu ε d hd hw fun v c w hε hv => ?_
  have key : ((End.leg v 0, w, End.cap c) ∈ d.strands ∨
      (End.cap c, w, End.leg v 0) ∈ d.strands) → False := by
    intro ht
    refine hβ.2 ε s e ⟨d, v, c, w, ?_, hd, hw, hε, hv, ht⟩
    refine Eq.trans ?_ (mk_skeleton_eq_mk d hd)
    rw [← skeleton_unit_skeleton]
    exact hs.symm
  exact ⟨fun h' => key (Or.inl h'), fun h' => key (Or.inr h')⟩

/-- **With a cap series that is its own conjugate the value is a homomorphic expansion.** -/
theorem IsConjugatePair.isHomomorphicExpansionO (h : IsConjugatePair V V C)
    (hC : tailSignSeries K (fun _ => true) C = C)
    (hF : IsValueFamily (standardFamily V V C))
    (hu : ∀ (ε : End) (d : Diagram Bool), d.Valid → d.WenFree →
      value K true (BoxValues.standard (fun _ => V) C) (unzipAt ε d) = fun m =>
        aux K true (Sum.inl (Sum.inr (Sum.inl ε)))
          (value K true (BoxValues.standard (fun _ => V) C) d m))
    (hπ : ∃ π : ∀ m α, ArrowSpace K true α m →ₗ[K] wTFo.GradPiece K m α,
      (∀ m α (g : IsHomomorphicExpansion.ArrowGen ORel ofoamAux
          (fun g => foamGen (Sum.inl g)) m α.1)
        (hg : ArrowSpace.of K true g.1 ∈ ArrowSpace.part K true α m),
      ∃ h : IsHomomorphicExpansion.resolution ORel ofoamAux
          (fun g => foamGen (Sum.inl g)) K m α.1 g ∈ wTFo.augSubmodule K m α,
        π m α (⟨ArrowSpace.of K true g.1, hg⟩ : ArrowSpace K true α m) =
          wTFo.gradMk K m α ⟨_, h⟩) ∧ ∀ m α, Function.Surjective (π m α)) :
    IsHomomorphicExpansionO K (foamValue (BoxValues.standard (fun _ => V) C)) := by
  obtain ⟨π, hres, hsurj⟩ := hπ
  exact ⟨⟨π, hres, hF.isAExpansion_foamValue standard_mem_standardFamily
    (fun _ => GradedCompletion.component_zero_exp _) component_one_crossingSeries
    h.component_zero_vertex (fun w => component_zero_switchSeries _ h.cap.component_zero)
    π hres hsurj⟩, fun β a => hF.foamValue_standard_op β (fun ε _ _ d hd hw _ => hu ε d hd hw)
      (fun _ _ => Or.inr hC) a⟩

end ArrowSpace

end WFoamB
