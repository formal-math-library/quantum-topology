/-
The vanishing cycles of a sum of squares along the space of the other coordinates.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Sheafified.LocalCone
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.Boxes

/-!
# Vanishing cycles of a sum of squares

On `ℂ ^ l × ℂ ^ m` let `f (x, y) = ∑ i, y i ^ 2`.  Along `y = 0` the vanishing cycles of `f` with
constant twist, shifted by the dimension `l + m`, have stalks of dimension one in degree `-l` and
zero in the others.  For `l = 0` this is a Morse point, whose nearby fibre has classes in degree
`m - 1`.

## Main results

* `FarTopology.SkeinFloer.finrank_stalk_sumSquares`.
-/

open AlgebraicTopology Metric Set Topology TopologicalSpace CategoryTheory Limits
  TopCat.Sheaf.Microlocal

noncomputable section

namespace FarTopology.SkeinFloer

/-- The space of the parameters and the variables of a sum of squares. -/
abbrev squaresSpace (l m : ℕ) : TopCat.{0} := TopCat.of ((Fin l → ℂ) × (Fin m → ℂ))

/-- The sum of the squares of the variables. -/
abbrev sumSquares (l m : ℕ) : squaresSpace l m → ℂ := fun p => ∑ i, p.2 i ^ 2

/-- The parameters as the critical set of the sum of squares. -/
def squaresAxis (l m : ℕ) : TopCat.of (Fin l → ℂ) ⟶ squaresSpace l m :=
  TopCat.ofHom ⟨fun x => (x, 0), by fun_prop⟩

/-- The variables over an open set. -/
abbrev squaresCoord {l m : ℕ} (W : Opens (squaresSpace l m)) : C(W, Fin m → ℂ) :=
  ⟨fun u => u.1.2, continuous_snd.comp continuous_subtype_val⟩

variable (k : Type) [Field k] {l m : ℕ}

/-- Boxes form a basis of neighbourhoods of the points of the axis. -/
theorem exists_isCoordBox_sumSquares (x : Fin l → ℂ) {N : Set (squaresSpace l m)}
    (hN : N ∈ 𝓝 (squaresAxis l m x)) :
    ∃ W : Opens (squaresSpace l m), squaresAxis l m x ∈ W ∧ (W : Set (squaresSpace l m)) ⊆ N ∧
      (∀ n, pointClasses k W n = ⊤) ∧
      IsCoordBox (f := sumSquares l m) k (squaresCoord W) fun _ => rfl := by
  cases m with
  | zero =>
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨⟨ball _ δ, isOpen_ball⟩, mem_ball_self hδ, hsub, fun n => ?_, trivial⟩
    have := (convex_ball (E := (Fin l → ℂ) × (Fin 0 → ℂ)) (squaresAxis l 0 x) δ).contractibleSpace
      ⟨_, mem_ball_self hδ⟩
    exact pointClasses_eq_top_of_contractibleSpace
  | succ d =>
    let e : OpenPartialHomeomorph ((Fin l → ℂ) × SplitCoord d) (squaresSpace l (d + 1)) :=
      ((Homeomorph.refl (Fin l → ℂ)).prodCongr
        (splitComplexHomeomorph d)).toOpenPartialHomeomorph
    have he : e (x, 0) = squaresAxis l (d + 1) x := Prod.ext rfl (funext fun i => rfl)
    obtain ⟨δ, hδ, hdom, hbN, hopen, hmem⟩ :=
      exists_coordinateBox_subset (e := e) (x₀ := x) (mem_univ _) (N := N) (he.symm ▸ hN)
    rw [he] at hmem
    have hf : ∀ p ∈ germDomain (ball x δ) (EuclideanSpace ℝ (Fin (d + 1))) δ,
        sumSquares l (d + 1) (e p) = splitSquare p.2 := fun p _ => by
      rw [← congrArg splitSquare ((splitComplexHomeomorph d).left_inv p.2)]
      exact (splitSquare_splitOfComplex _).symm
    refine ⟨⟨coordinateBox e (ball x δ) δ, hopen⟩, hmem, hbN,
      fun n => pointClasses_coordinateBox_eq_top hdom (convex_ball _ _) (mem_ball_self hδ) hδ,
      nonempty_logLocus_coordinateBox hdom hf (mem_ball_self hδ) hδ, ?_,
      fun n hn => pointClasses_logLocus_eq_top hdom hf (convex_ball _ _) (mem_ball_self hδ) hδ hn⟩
    have key : splitCoordMap (W := ⟨coordinateBox e (ball x δ) δ, hopen⟩) (squaresCoord _) =
        boxCoordinate hdom := ContinuousMap.ext fun u => rfl
    have hgen : ∀ (y : C(coordinateBox e (ball x δ) δ, SplitCoord d))
        (hy : ∀ u, splitSquare (y u) = sumSquares l (d + 1) u.1), y = boxCoordinate hdom →
        IsReducedGenerator k (vanishingClass k y hy) := by
      rintro _ _ rfl
      exact isReducedGenerator_vanishingClass hdom hf (convex_ball _ _) (mem_ball_self hδ) hδ
    exact hgen _ _ key

/-- **The vanishing cycles of a sum of squares** are of dimension one in degree `-l` along the
space of the parameters, and zero in the other degrees. -/
theorem finrank_stalk_sumSquares (x : Fin l → ℂ) (j : ℤ) :
    Module.finrank k ((moduleStalk k x).obj ((twistedVanishingCycles k (sumSquares l m) (fun _ => 1)
      (squaresAxis l m) ((l : ℤ) + m)).homology j)) = if j = -(l : ℤ) then 1 else 0 := by
  let r : ∀ W : Opens (squaresSpace l m), C(W, ℂ) := fun W => ContinuousMap.const W 1
  have hr : ∀ (W : Opens (squaresSpace l m)) u, r W u ^ 2 = 1 := fun W u => one_pow 2
  have h0 : ∀ (W : Opens (squaresSpace l m)) u, r W u ≠ 0 := fun W u => one_ne_zero
  split_ifs with hj
  · have hb := localConeClass_smul_bijective k (sumSquares l m) (fun _ => 1) (squaresAxis l m)
      ((l : ℤ) + m) (j := j) (m := (m : ℤ) - 1) (by omega) (O := ⊤) (x := x) (Opens.mem_top _)
      (sheetGenerator k (sumSquares l m) (r ⊤) (hr ⊤) (h0 ⊤) (squaresCoord ⊤) fun _ => rfl)
      fun V hV => by
        obtain ⟨W, hxW, hWV, hW, hbox⟩ :=
          exists_isCoordBox_sumSquares k x (V.isOpen.mem_nhds hV)
        have : Nonempty W := ⟨⟨_, hxW⟩⟩
        refine ⟨W, le_top, hWV, hxW, ?_⟩
        rw [localConeRes_sheetGenerator (r ⊤) (hr ⊤) (h0 ⊤) le_top (r W) (hr W) (h0 W)
          (fun _ => rfl) (squaresCoord ⊤) (fun _ => rfl) (squaresCoord W) (fun _ => rfl)
          fun _ => rfl]
        exact bijective_smul_sheetGenerator (r W) (hr W) (h0 W) hW hbox
    exact (LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ _) hb).finrank_eq.symm.trans
      (Module.finrank_self k)
  · have hz := isZero_homology_twistedVanishingCycles k (sumSquares l m) (fun _ => 1)
      (squaresAxis l m) ((l : ℤ) + m) (j := j) (m := (l : ℤ) + m - 1 + j) rfl fun y V hV c => by
        obtain ⟨W, hxW, hWV, hW, hbox⟩ :=
          exists_isCoordBox_sumSquares k y (V.isOpen.mem_nhds hV)
        have : Nonempty W := ⟨⟨_, hxW⟩⟩
        have := ModuleCat.subsingleton_of_isZero
          (isZero_homology_localCone_of_ne (φ := fun _ => 1) (r W) (hr W) (h0 W) hW hbox
            (j := (l : ℤ) + m - 1 + j) (by omega))
        exact ⟨W, hWV, hxW, Subsingleton.elim _ _⟩
    have : (moduleStalk (X := TopCat.of (Fin l → ℂ)) k x).Additive :=
      Functor.additive_of_preserves_binary_products _
    have := ModuleCat.subsingleton_of_isZero ((moduleStalk k x).map_isZero hz)
    exact Module.finrank_zero_of_subsingleton

end FarTopology.SkeinFloer

end
