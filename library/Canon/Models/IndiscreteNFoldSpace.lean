import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Looping


universe u

namespace IndiscreteNFoldSpace

open CategoryTheory Opposite Simplicial Topology
open CategoryTheory.NFoldSimplicialObject

theorem continuous_to_indiscrete {Z Y : Type} [TopologicalSpace Z] [TopologicalSpace Y]
    [IndiscreteTopology Y] (g : Z → Y) : Continuous g := by
  have := IndiscreteTopology.eq_top Y
  subst this
  exact continuous_top

theorem indiscrete_coreflection (Y : Type) [TopologicalSpace Y] [IndiscreteTopology Y] :
    IndiscreteTopology (WithGeneratedByTopology (fun n : ℕ => Fin n → ℝ) Y) := by
  refine ⟨eq_top_iff.2 fun U hU => ?_⟩
  change IsOpen[⊤] U
  rw [TopologicalSpace.isOpen_top_iff]
  rcases U.eq_empty_or_nonempty with h | ⟨a, haU⟩
  · exact Or.inl h
  by_cases hb : U = Set.univ
  · exact Or.inr hb
  exfalso
  obtain ⟨b, hbU⟩ := (Set.ne_univ_iff_exists_notMem U).1 hb
  let g : C(Fin 1 → ℝ, Y) :=
    ⟨fun v => if v 0 = 0 then WithGeneratedByTopology.equiv a else WithGeneratedByTopology.equiv b,
      continuous_to_indiscrete _⟩
  have hU' := (WithGeneratedByTopology.isOpen_iff (U := U)).1 hU (i := 1) g
  let S : Set (Fin 1 → ℝ) := {v | v 0 = 0}
  have hset : (g ⁻¹' (WithGeneratedByTopology.equiv.symm ⁻¹' U)) = S := by
    ext v
    change (if v 0 = 0 then a else b) ∈ U ↔ v 0 = 0
    by_cases hv : v 0 = 0
    · rw [if_pos hv]; exact ⟨fun _ => hv, fun _ => haU⟩
    · rw [if_neg hv]; exact ⟨fun h => absurd h hbU, fun h => absurd h hv⟩
  rw [hset] at hU'
  have hcl : IsClosed S := isClosed_eq (continuous_apply 0) continuous_const
  rcases isClopen_iff.1 ⟨hcl, hU'⟩ with h0 | h1
  · have h : (0 : Fin 1 → ℝ) ∈ S := rfl
    rw [h0] at h; exact h
  · have h : (fun _ => (1 : ℝ)) ∈ S := by rw [h1]; trivial
    exact one_ne_zero h

theorem indiscrete_continuousMap (Z Y : Type) [TopologicalSpace Z] [TopologicalSpace Y]
    [IndiscreteTopology Y] : IndiscreteTopology C(Z, Y) := by
  refine ⟨eq_top_iff.2 ?_⟩
  rw [ContinuousMap.compactOpen_eq, TopologicalSpace.le_generateFrom_iff_subset_isOpen]
  rintro _ ⟨K, -, U, hU, rfl⟩
  change IsOpen[⊤] _
  rw [TopologicalSpace.isOpen_top_iff]
  rcases (IndiscreteTopology.isOpen_iff U).1 hU with rfl | rfl
  · by_cases hK : K = ∅
    · right; ext f; simp [hK]
    · left; ext f
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hf
      obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.2 hK
      exact hf hz
  · right; ext f; simp

theorem indiscrete_homObject {m : ℕ} (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{0})
    (hX : ∀ k, IndiscreteTopology (X.obj k)) (x y : X.obj fun _ => op ⦋0⦌)
    (k : Fin m → SimplexCategoryᵒᵖ) : IndiscreteTopology ((homObject X x y).obj k) := by
  have h0 : IndiscreteTopology ((level X 0).obj k) := hX _
  have h1 : IndiscreteTopology ((level X 1).obj k) := hX _
  have hc : IndiscreteTopology C(unitInterval, (level X 0).obj k) :=
    indiscrete_continuousMap _ _
  have hs : IndiscreteTopology (homSpace X x y k) :=
    Topology.IsInducing.subtypeVal.indiscreteTopology
  exact indiscrete_coreflection (homSpace X x y k)

theorem subsingleton_zerothHomotopy (Z : Type) [TopologicalSpace Z] [IndiscreteTopology Z] :
    Subsingleton (ZerothHomotopy Z) := by
  refine ⟨fun a b => ?_⟩
  induction a using ZerothHomotopy.rec with | mk a => ?_
  induction b using ZerothHomotopy.rec with | mk b => ?_
  refine ZerothHomotopy.sound ⟨⟨fun t => if (t : ℝ) = 1 then b else a, ?_⟩, ?_, ?_⟩
  · exact continuous_to_indiscrete _
  · simp
  · simp

abbrev ind : DeltaGenerated.{0} := TopCat.toDeltaGenerated.obj (@TopCat.of Bool ⊤)

abbrev indN (n : ℕ) : NFoldSimplicialObject n DeltaGenerated.{0} := (Functor.const _).obj ind

theorem indiscrete_ind : IndiscreteTopology ind := @indiscrete_coreflection Bool ⊤ _

abbrev xt : (indN 2).obj fun _ => op ⦋0⦌ := (true : Bool)

abbrev homT : NFoldSimplicialObject 1 DeltaGenerated.{0} := homObject (indN 2) xt xt

abbrev idT : homT.obj fun _ => op ⦋0⦌ := idLoop (indN 2) xt

theorem indiscrete_homT (k : Fin 1 → SimplexCategoryᵒᵖ) : IndiscreteTopology (homT.obj k) :=
  indiscrete_homObject _ (fun _ => indiscrete_ind) _ _ _

noncomputable def loopPt (k : Fin 1 → SimplexCategoryᵒᵖ) : homSpace (indN 2) xt xt k :=
  have hI : IndiscreteTopology ((level (indN 2) 0).obj k) := indiscrete_ind
  ⟨(⟨fun t => (if (t : ℝ) = 1 then false else true : Bool), continuous_to_indiscrete _⟩,
    (false : Bool),
    ⟨fun t => (if (t : ℝ) = 1 then true else false : Bool), continuous_to_indiscrete _⟩),
    by change (if ((0 : unitInterval) : ℝ) = 1 then false else true) = true; simp,
    by change (if ((1 : unitInterval) : ℝ) = 1 then false else true) = false; simp,
    by change (if ((0 : unitInterval) : ℝ) = 1 then true else false) = false; simp,
    by change (if ((1 : unitInterval) : ℝ) = 1 then true else false) = true; simp⟩

noncomputable def twoPt : homSpace homT idT idT fun _ => op ⦋0⦌ :=
  have hI : IndiscreteTopology ((level homT 0).obj fun _ => op ⦋0⦌) := indiscrete_homT _
  let F : (level homT 1).obj fun _ => op ⦋0⦌ := loopPt _
  let d1 : (level homT 0).obj fun _ => op ⦋0⦌ :=
    (((curryAt 0 homT).map (SimplexCategory.δ 1).op).app fun _ => op ⦋0⦌).hom.hom F
  let d0 : (level homT 0).obj fun _ => op ⦋0⦌ :=
    (((curryAt 0 homT).map (SimplexCategory.δ 0).op).app fun _ => op ⦋0⦌).hom.hom F
  let dg : (level homT 0).obj fun _ => op ⦋0⦌ := degen homT idT fun _ => op ⦋0⦌
  ⟨(⟨fun t => if (t : ℝ) = 1 then d1 else dg, continuous_to_indiscrete _⟩, F,
    ⟨fun t => if (t : ℝ) = 1 then dg else d0, continuous_to_indiscrete _⟩),
    by change (if ((0 : unitInterval) : ℝ) = 1 then d1 else dg) = dg; exact if_neg (by simp),
    by change (if ((1 : unitInterval) : ℝ) = 1 then d1 else dg) = d1; exact if_pos (by simp),
    by change (if ((0 : unitInterval) : ℝ) = 1 then dg else d0) = d0; exact if_neg (by simp),
    by change (if ((1 : unitInterval) : ℝ) = 1 then dg else d0) = dg; exact if_pos (by simp)⟩

theorem twoPt_ne : twoPt ≠ idLoop homT idT := by
  intro h
  have h1 := congrArg (fun p : homSpace homT idT idT (fun _ => op ⦋0⦌) => p.1.2.1) h
  have h2 := congrArg (fun q : homSpace (indN 2) xt xt (fun _ => op ⦋1⦌) => q.1.2.1) h1
  exact Bool.false_ne_true h2

abbrev pt : DeltaGenerated.{0} := DeltaGenerated.of PUnit.{1}

abbrev ptN (n : ℕ) : NFoldSimplicialObject n DeltaGenerated.{0} := (Functor.const _).obj pt

theorem subsingleton_homObject_ptN (x y : (ptN 2).obj fun _ => op ⦋0⦌)
    (k : Fin 1 → SimplexCategoryᵒᵖ) : Subsingleton ((homObject (ptN 2) x y).obj k) := by
  have a0 : Subsingleton ((level (ptN 2) 0).obj k) := show Subsingleton PUnit from inferInstance
  have a1 : Subsingleton ((level (ptN 2) 1).obj k) := show Subsingleton PUnit from inferInstance
  change Subsingleton (homSpace (ptN 2) x y k)
  infer_instance

theorem subsingleton_twoMorphisms_ptN (x y : (ptN 2).obj fun _ => op ⦋0⦌)
    (f g : (homObject (ptN 2) x y).obj fun _ => op ⦋0⦌) :
    Subsingleton ((homObject (homObject (ptN 2) x y) f g).obj fun _ => op ⦋0⦌) := by
  have : Subsingleton ((level (homObject (ptN 2) x y) 0).obj fun _ => op ⦋0⦌) :=
    subsingleton_homObject_ptN x y _
  have : Subsingleton ((level (homObject (ptN 2) x y) 1).obj fun _ => op ⦋0⦌) :=
    subsingleton_homObject_ptN x y _
  change Subsingleton (homSpace (homObject (ptN 2) x y) f g _)
  infer_instance

end IndiscreteNFoldSpace
