import Canon.WFoam.Expansion.OperationSet
import Canon.Lemmas.WFoam.Symbol.ArrowsToGraded

/-!
# Wiring diagrams alone give the powers of the augmentation ideal

A foam with singular crossings is glued by wiring diagrams from single singular crossings and
pieces without crossings.  So a set of operations that has all wiring diagrams gives, on every
skeleton, the powers of the augmentation ideal of the orientable w-tangled foams, and homomorphic
expansions for these operations are expansions of `wTFo` that commute with them.

## Main results

* `WFoamB.augSubmodule_wTFoWith`: the powers.
* `WFoamB.isHomomorphicExpansionWith_iff_on`: the expansions.
* `WFoamB.isHomomorphicExpansionOn_univ`: the expansions for all operations.
* `WFoamB.wiring_mem_capFree`: the set of operations of Theorem 4.23 has the wiring diagrams.
-/

namespace WFoamB

open Diagram AlgStructure

variable {K : Type*} [Field K] {P : Set oSkeletonSig.Op}

/-- The singular foam of a diagram is, on some skeleton, in the power of the wiring diagrams. -/
theorem exists_mapDomain_eq_altClass (hP : ∀ D, (Sum.inl D : oSkeletonSig.Op) ∈ P)
    {d : Diagram Bool} (hd : d.Valid) (hw : d.WenFree) :
    ∃ (α : oSkeletonSig.Kind) (f : wTFo.Obj α →₀ K),
      AugPow (wTFoWith P) K d.chords.length α f ∧
        Finsupp.mapDomain Subtype.val f = altClass K ORel ofoamAux d := by
  have h := isFoamData_wTFo
  refine ClosedUnderGluing.of_valid (P := fun d : Diagram Bool =>
    ∃ (α : oSkeletonSig.Kind) (f : wTFo.Obj α →₀ K),
      AugPow (wTFoWith P) K d.chords.length α f ∧
      Finsupp.mapDomain Subtype.val f = altClass K ORel ofoamAux d) ?_ hd (Or.inr hw)
  -- a piece without crossings
  have h0 : ∀ d : Diagram Bool, d.Valid → d.WenFree → d.chords = [] →
      ∃ (α : oSkeletonSig.Kind) (f : wTFo.Obj α →₀ K),
        AugPow (wTFoWith P) K d.chords.length α f ∧
          Finsupp.mapDomain Subtype.val f = altClass K ORel ofoamAux d := fun d hd hA hc => by
    refine ⟨⟨_, _, h.generated d hd hA, rfl⟩,
      Finsupp.single ⟨_, h.generated d hd hA, rfl⟩ 1,
      ?_, ?_⟩
    · rw [hc]
      exact AugPow.all (O := wTFoWith P) _ _
    · rw [altClass_of_chords_eq_nil hd hc]
      exact Finsupp.mapDomain_single
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro d d' hd hd' hs ⟨α, f, hf, he⟩
    have hl : d'.chords.length = d.chords.length := congrArg List.length hs.2.2.2.1
    exact ⟨α, f, hl ▸ hf, he.trans (altClass_eq_of_cong (K := K) hl fun S _ =>
      Cong.of ORel ofoamAux (h.same (hd.kept S) (hd'.kept S) (hs.kept S)))⟩
  · rintro a b ha hb ⟨α, f, hf, he⟩ ⟨β, g, hg, he'⟩
    let k : ∀ j : Fin [α, β].length, wTFo.Obj ([α, β].get j) →₀ K := fun j => match j with
      | ⟨0, _⟩ => f
      | ⟨1, _⟩ => g
    refine ⟨_, wTFo.opLin K (Sum.inl (⟨[], [], emptyWiring⟩, [α, β])) k, ?_, ?_⟩
    · rw [chords_juxt, List.length_append]
      exact (Fin.sum_univ_two ![a.chords.length, b.chords.length]) ▸
        AugPow.op (O := wTFoWith P) (k := K)
          ⟨Sum.inl (⟨[], [], emptyWiring⟩, [α, β]), hP _⟩
          ![a.chords.length, b.chords.length] k
          fun j => match j with
            | ⟨0, _⟩ => hf
            | ⟨1, _⟩ => hg
    · rw [altClass_juxt ha hb, ← he, ← he', ← h.rewire_juxtClassLin (v := Subtype.val)
        (w := Subtype.val) (fun x => x.2.1) (fun x => x.2.1) f g,
        ← congrArg (juxtClassLin _) (h.juxtClassLin_empty (v := Subtype.val) (fun x => x.2.1) g)]
      exact mapDomain_opLin_wiring ⟨[], [], emptyWiring⟩ [α, β] k
  · rintro ins out D d hd - ⟨α, f, hf, he⟩
    let k : ∀ j : Fin [α].length, wTFo.Obj ([α].get j) →₀ K := fun j => match j with
      | ⟨0, _⟩ => f
    refine ⟨_, wTFo.opLin K (Sum.inl (⟨ins, out, D⟩, [α])) k, ?_, ?_⟩
    · rw [chords_rewire]
      exact (Fin.sum_univ_one fun _ : Fin 1 => d.chords.length) ▸
        AugPow.op (O := wTFoWith P) (k := K) ⟨Sum.inl (⟨ins, out, D⟩, [α]), hP _⟩
          (fun _ => d.chords.length) k
          fun j => match j with | ⟨0, _⟩ => hf
    · rw [altClass_rewire D hd, ← he,
        ← h.juxtClassLin_empty (v := Subtype.val) (fun x => x.2.1) f]
      exact mapDomain_opLin_wiring ⟨ins, out, D⟩ [α] k
  · exact h0 _ valid_empty h.adm_empty rfl
  · intro s
    have hv : (WFoamB.crossing s).Valid := by revert s; decide
    have hA : (WFoamB.crossing s).WenFree := by revert s; decide
    have hA' : ((WFoamB.crossing s).skeleton : Diagram Bool).WenFree := by cases s <;> decide
    have hs : (classOf ORel ofoamAux (WFoamB.crossing s).skeleton).skeleton =
        (classOf ORel ofoamAux (WFoamB.crossing s)).skeleton :=
      (Quot.sound (Cong.of _ _ (Or.inr ⟨hv, rfl⟩))).symm
    let α : oSkeletonSig.Kind := ⟨_, _, h.generated _ hv hA, rfl⟩
    let x : wTFo.Obj α := ⟨_, h.generated _ hv hA, rfl⟩
    let y : wTFo.Obj α := ⟨_, h.generated _ hv.skeleton hA', hs⟩
    refine ⟨α, Finsupp.single x 1 + Finsupp.single y (-1), ?_, ?_⟩
    · refine AugPow.aug (O := wTFoWith P) _ _ ?_
      erw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]
      exact add_neg_cancel 1
    · have hsum := single_classOf_eq_sum (K := K) (M := ORel) (u := ofoamAux) hv
      rw [show (Finset.range (WFoamB.crossing s).chords.length).powerset =
          {∅, Finset.range (WFoamB.crossing s).chords.length} from rfl,
        Finset.sum_pair (by simp [WFoamB.crossing, chords_mk]), altSum_empty, keptClass,
        kept_empty] at hsum
      erw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
      rw [Finsupp.single_neg, hsum, altClass]
      abel
  · intro t a b c
    exact h0 _ (by revert t a b c; decide) (by revert t a b c; decide) rfl
  · exact h0 _ (by decide) (by decide) rfl
  · exact h0 _ valid_capOut (by decide) rfl

/-- **With all wiring diagrams the powers are those of all the operations.** -/
theorem augSubmodule_wTFoWith (hP : ∀ D, (Sum.inl D : oSkeletonSig.Op) ∈ P) (m : ℕ)
    (α : oSkeletonSig.Kind) :
    (wTFoWith P).augSubmodule K m α = wTFo.augSubmodule K m α := by
  refine le_antisymm (fun f hf => ?_) fun f hf => ?_
  · suffices key : ∀ n β (g : (wTFoWith P).Obj β →₀ K), AugPow (wTFoWith P) K n β g →
        AugPow wTFo K n β g from key m α f hf
    intro n β g hg
    induction hg with
    | zero m α => exact AugPow.zero (O := wTFo) m α
    | all α f => exact AugPow.all (O := wTFo) α f
    | aug α f h => exact AugPow.aug (O := wTFo) α f h
    | op β t g _ ih => exact AugPow.op (O := wTFo) β.1 t g ih
    | add m α f g _ _ hf hg => exact AugPow.add (O := wTFo) m α f g hf hg
    | smul m α c f _ hf => exact AugPow.smul (O := wTFo) m α c f hf
    | anti m α f _ hf => exact AugPow.anti (O := wTFo) m α f hf
  have hinj : Function.Injective (Subtype.val : wTFo.Obj α → FoamClass ORel ofoamAux) :=
    Subtype.val_injective
  have hle : singPart K ORel ofoamAux Diagram.WenFree m ≤
      ((wTFoWith P).augSubmodule K m α).comap (Finsupp.lcomapDomain Subtype.val hinj) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨d, hd, hw, hm, rfl⟩
    obtain ⟨β, g, hg, hge⟩ := exists_mapDomain_eq_altClass (K := K) hP hd hw
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hm
    have hg' : AugPow (wTFoWith P) K m β g := by
      rw [hl] at hg
      clear hl
      induction l with
      | zero => exact hg
      | succ l ih => exact ih (AugPow.anti (O := wTFoWith P) _ β g hg)
    rw [← hge]
    change Finsupp.lcomapDomain Subtype.val hinj (Finsupp.mapDomain Subtype.val g) ∈
      (wTFoWith P).augSubmodule K m α
    by_cases hβ : β = α
    · subst hβ
      rw [show Finsupp.lcomapDomain Subtype.val hinj (Finsupp.mapDomain Subtype.val g) = g from
        Finsupp.comapDomain_mapDomain _ hinj g]
      exact hg'
    · rw [show Finsupp.lcomapDomain Subtype.val hinj (Finsupp.mapDomain Subtype.val g) = 0 from
        Finsupp.ext fun x => Finsupp.mapDomain_of_notMem_range _ _ fun ⟨y, hy⟩ =>
          hβ (Subtype.ext (y.2.2.symm.trans ((congrArg FoamClass.skeleton hy).trans x.2.2)))]
      exact Submodule.zero_mem _
  have h := Submodule.mem_comap.1 (hle (isFoamData_wTFo.mapDomain_mem_singPart hf))
  rwa [show Finsupp.lcomapDomain Subtype.val hinj (Finsupp.mapDomain Subtype.val f) = f from
    Finsupp.comapDomain_mapDomain _ hinj f] at h

set_option maxSynthPendingDepth 5 in
set_option backward.isDefEq.respectTransparency false in
/-- **With all wiring diagrams a homomorphic expansion for the operations in `P` is an expansion of
the orientable w-tangled foams that commutes with them.** -/
theorem isHomomorphicExpansionWith_iff_on (hP : ∀ D, (Sum.inl D : oSkeletonSig.Op) ∈ P)
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m) :
    IsHomomorphicExpansionWith K P Z ↔ IsHomomorphicExpansionOn K P Z := by
  let Q : (ℕ → ∀ α : oSkeletonSig.Kind, Submodule K (wTFo.Obj α →₀ K)) → Prop :=
    fun S =>
    ∃ π : ∀ m α, ArrowSpace K true α m →ₗ[K]
        S m α ⧸ (S (m + 1) α).comap (S m α).subtype,
      (∀ m α (g : IsHomomorphicExpansion.ArrowGen ORel ofoamAux
          (fun g => foamGen (Sum.inl g)) m α.1)
          (hg : ArrowSpace.of K true g.1 ∈ ArrowSpace.part K true α m),
        ∃ h : IsHomomorphicExpansion.resolution ORel ofoamAux
            (fun g => foamGen (Sum.inl g)) K m α.1 g ∈ S m α,
          π m α (⟨ArrowSpace.of K true g.1, hg⟩ : ArrowSpace K true α m) =
            Submodule.Quotient.mk ⟨_, h⟩) ∧
        (∀ m α, Function.Surjective (π m α)) ∧
          ∀ m α (f : S m α), (∀ j < m, wTFo.extend K Z α f j = 0) ∧
            ∀ a, π m α a = Submodule.Quotient.mk f → wTFo.extend K Z α f m = a
  have hS : (fun m α => (wTFoWith P).augSubmodule K m α) =
      fun m α => wTFo.augSubmodule K m α :=
    funext fun m => funext fun α => augSubmodule_wTFoWith hP m α
  exact and_congr (Iff.of_eq (congrArg Q hS))
    ⟨fun h β a hβ => h ⟨β, hβ⟩ a, fun h β a => h β.1 a β.2⟩

/-- The expansions that commute with all operations are the homomorphic expansions. -/
theorem isHomomorphicExpansionOn_univ
    {Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m} :
    IsHomomorphicExpansionOn K Set.univ Z ↔ IsHomomorphicExpansionO K Z :=
  and_congr_right fun _ => forall₂_congr fun _ _ => imp_iff_right trivial

/-- The operations of Theorem 4.23 (4) have every wiring diagram. -/
theorem wiring_mem_capFree (D) :
    (Sum.inl D : oSkeletonSig.Op) ∈ capFreeWenjugationPositiveDiscOperations :=
  ⟨(fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩

end WFoamB
