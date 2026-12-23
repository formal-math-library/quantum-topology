import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternFramingPaths
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternStraightHom

/-!
# Paths of families read between standard families

A path of families gives, through the canonical paths of its ends, a class of paths between the
standard families of their orders. Reading is functorial and commutes with renumbering. A path with
continuous positions and framings `1` is read as the motion of its raised positions in the upper
half plane; so, when these stay in a crossing cell, it is read as the one class of that cell.

## Main definitions

* `Canon.GluingPattern.conjugateClass`: a path read between standard families.

## Main results

* `Canon.GluingPattern.conjugateClass_eq_ofTuple`: a path whose raised positions stay in a crossing
  cell is read as any motion in that cell.
* `Canon.GluingPattern.map_subfamily_conjugateClass`: reading commutes with renumbering.
-/

open Set Topology Complex CategoryTheory
open scoped unitInterval

noncomputable section

namespace Canon.GluingPattern

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

/-- The class of a path of families read between standard families. -/
def conjugateClass {c c' : P.PointFamily r} (p : Path c c') {ν ν' : Equiv.Perm (Fin r)}
    (h : P.order c = ν) (h' : P.order c' = ν') :
    FundamentalGroupoid.mk (P.standardFamily ν) ⟶ FundamentalGroupoid.mk (P.standardFamily ν') :=
  inv (P.canonicalHom c h) ≫ pathHom p ≫ P.canonicalHom c' h'

variable {P} {c c' c'' d : P.PointFamily r} {ν ν' ν'' μ : Equiv.Perm (Fin r)}

theorem conjugateClass_eq {p q : Path c c'} (hpq : p.Homotopic q) (h : P.order c = ν)
    (h' : P.order c' = ν') : P.conjugateClass p h h' = P.conjugateClass q h h' := by
  rw [conjugateClass, conjugateClass, pathHom_eq hpq]

/-- Reading is functorial. -/
theorem conjugateClass_trans (p : Path c c') (q : Path c' c'') (h : P.order c = ν)
    (h' : P.order c' = ν') (h'' : P.order c'' = ν'') :
    P.conjugateClass (p.trans q) h h'' =
      P.conjugateClass p h h' ≫ P.conjugateClass q h' h'' := by
  rw [conjugateClass, conjugateClass, conjugateClass, pathHom_trans]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]

/-- Reading a square. -/
theorem conjugateClass_comp_eq {p : Path c c'} {m : Path c' c''} {l : Path c d}
    {q : Path d c''} (hsq : (p.trans m).Homotopic (l.trans q)) (h : P.order c = ν)
    (h' : P.order c' = ν') (h'' : P.order c'' = ν'') (hd : P.order d = μ) :
    P.conjugateClass p h h' ≫ P.conjugateClass m h' h'' =
      P.conjugateClass l h hd ≫ P.conjugateClass q hd h'' := by
  rw [← conjugateClass_trans, ← conjugateClass_trans]
  exact conjugateClass_eq hsq h h''

/-- The raised positions of a family, as a tuple. -/
def raisedTuple (c : P.PointFamily r) : HalfPlaneTuple r :=
  ⟨fun i => P.position (c.point i) + 3 * Complex.I,
    fun _ _ h => c.2.1 (P.injective_position (add_right_cancel h)),
    fun _ => P.im_position_add_pos _⟩

theorem ofTuple_raisedTuple (hf : ∀ i, c.framing i = 1) :
    P.ofTuple (raisedTuple c) = P.raise c 1 :=
  Subtype.ext (funext fun i => Prod.ext (by simp [raisedTuple, raise, ofTuple]) (hf i).symm)

/-- When the raised positions are strictly in an order, that is the order of the family. -/
theorem order_eq_of_strictlyOrdered
    (hs : HalfPlaneTuple.StrictlyOrdered ν (raisedTuple c).1) : P.order c = ν :=
  P.order_eq_iff.2 fun a b hab => lexKey_lt_lexKey.2 (.inl (by
    simpa [raisedTuple] using hs hab))

/-- Raised positions and the straight line to the standard tuple give the canonical class. -/
theorem canonicalHom_eq (hf : ∀ i, c.framing i = 1)
    (hs : HalfPlaneTuple.StrictlyOrdered ν (raisedTuple c).1) (h : P.order c = ν) :
    P.canonicalHom c h = pathHom (((P.raisePath c).cast rfl (ofTuple_raisedTuple hf)).trans
      ((HalfPlaneTuple.line hs (HalfPlaneTuple.strictlyOrdered_standard ν)).map
        P.ofTuple.continuous)) := by
  subst h
  refine congrArg pathHom (Path.ext (funext fun t => ?_))
  rw [canonicalPath, Path.cast_coe, Path.trans_apply]
  erw [Path.trans_apply]
  split_ifs
  · rfl
  · refine Subtype.ext (funext fun i => Prod.ext ?_ ?_)
    · show P.unfold (lineMapPoint _ _ _) = P.unfold ((HalfPlaneTuple.line hs
        (HalfPlaneTuple.strictlyOrdered_standard (P.order c)) _).1 i)
      show P.unfold _ = P.unfold ((AffineMap.lineMap (raisedTuple c).1
        (HalfPlaneTuple.standard (P.order c)).1 (_ : ℝ) : Fin r → ℂ) i)
      simp [raisedTuple, position_raise, position_standardFamily, HalfPlaneTuple.standard,
        lineMapPoint, AffineMap.lineMap_apply_module, mul_add]
    · show Complex.exp _ = (1 : ℂ)
      simp [raise, PointFamily.framing, standardFamily, lineMapPoint,
        show (c.1 i).2 = 1 from hf i]

/-- A path whose raised positions stay in a crossing cell is read as any motion in that cell. -/
theorem conjugateClass_eq_ofTuple {μ : Equiv.Perm (Fin r)} {m m' : Fin r}
    (hm : (m' : ℕ) = m + 1) (p : Path c c')
    (hpos : ∀ i, Continuous fun t => P.position ((p t).point i))
    (hf : ∀ t i, (p t).framing i = 1)
    (hcell : ∀ t, (raisedTuple (p t)).1 ∈ HalfPlaneTuple.crossingCell μ m m')
    (hs : HalfPlaneTuple.StrictlyOrdered ν (raisedTuple c).1)
    (hs' : HalfPlaneTuple.StrictlyOrdered ν' (raisedTuple c').1)
    (hν : ν = μ ∨ ν = μ * Equiv.swap m m') (hν' : ν' = μ ∨ ν' = μ * Equiv.swap m m')
    (q : Path (HalfPlaneTuple.standard ν) (HalfPlaneTuple.standard ν'))
    (hq : ∀ t, (q t).1 ∈ HalfPlaneTuple.crossingCell μ m m')
    (h : P.order c = ν) (h' : P.order c' = ν') :
    P.conjugateClass p h h' =
      pathHom (q.map P.ofTuple.continuous) := by
  have hin {z : HalfPlaneTuple r} {τ : Equiv.Perm (Fin r)} (hτ : τ = μ ∨ τ = μ * Equiv.swap m m')
      (hz : HalfPlaneTuple.StrictlyOrdered τ z.1) :
      z.1 ∈ HalfPlaneTuple.crossingCell μ m m' := by
    rcases hτ with rfl | rfl
    · exact hz.mem_crossingCell z.2.2 (Fin.lt_def.2 (by omega))
    · exact hz.mem_crossingCell_swap hm z.2.2
  let U : Path (raisedTuple c) (raisedTuple c') :=
    { toFun := fun t => raisedTuple (p t)
      continuous_toFun := (continuous_pi fun i => (hpos i).add continuous_const).subtype_mk _
      source' := by simp
      target' := by simp }
  have hf₀ : ∀ i, c.framing i = 1 := fun i => by simpa using hf 0 i
  have hf₁ : ∀ i, c'.framing i = 1 := fun i => by simpa using hf 1 i
  let R := (P.raisePath c).cast rfl (ofTuple_raisedTuple hf₀)
  let R' := (P.raisePath c').cast rfl (ofTuple_raisedTuple hf₁)
  let L := HalfPlaneTuple.line hs (HalfPlaneTuple.strictlyOrdered_standard ν)
  let L' := HalfPlaneTuple.line hs' (HalfPlaneTuple.strictlyOrdered_standard ν')
  let H : C(I × I, P.PointFamily r) := ⟨fun x => P.raise (p x.1) x.2,
    P.continuous_raise (p.continuous.comp continuous_fst) (fun i => (hpos i).comp continuous_fst)
      continuous_snd⟩
  have hsq : (p.trans R').Homotopic (R.trans (U.map P.ofTuple.continuous)) :=
    trans_homotopic_trans_of_square H p (U.map P.ofTuple.continuous) R R'
      (fun t => (P.raise_zero _).symm)
      (fun t => by
        simp only [U, Path.map_coe, Function.comp_apply]
        exact ofTuple_raisedTuple (hf t))
      (fun s => by simp [H, R, raisePath]) fun s => by simp [H, R', raisePath]
  have hmid : (U.trans L').Homotopic (L.trans q) := by
    refine HalfPlaneTuple.homotopic_of_mem_crossingCell (ν := μ) hm _ _ (fun t => ?_)
        fun t => ?_ <;>
      rw [Path.trans_apply] <;> split_ifs
    · exact hcell _
    · exact hin hν' (HalfPlaneTuple.strictlyOrdered_line hs'
        (HalfPlaneTuple.strictlyOrdered_standard ν') _)
    · exact hin hν (HalfPlaneTuple.strictlyOrdered_line hs
        (HalfPlaneTuple.strictlyOrdered_standard ν) _)
    · exact hq _
  refine (IsIso.inv_comp_eq _).2 ?_
  rw [canonicalHom_eq hf₀ hs h, canonicalHom_eq hf₁ hs' h']
  have e : pathHom (U.map P.ofTuple.continuous) ≫ pathHom (L'.map P.ofTuple.continuous) =
      pathHom (L.map P.ofTuple.continuous) ≫ pathHom (q.map P.ofTuple.continuous) := by
    rw [← pathHom_trans, ← pathHom_trans, ← Path.map_trans, ← Path.map_trans]
    exact pathHom_eq (hmid.map P.ofTuple)
  have e' : pathHom p ≫ pathHom R' = pathHom R ≫ pathHom (U.map P.ofTuple.continuous) := by
    rw [← pathHom_trans, ← pathHom_trans, pathHom_eq hsq]
  have key : pathHom p ≫ (pathHom R' ≫ pathHom (L'.map P.ofTuple.continuous)) =
      (pathHom R ≫ pathHom (L.map P.ofTuple.continuous)) ≫
        pathHom (q.map P.ofTuple.continuous) := by
    rw [← Category.assoc, e', Category.assoc, e, Category.assoc]
  exact key

/-- Reading commutes with renumbering. -/
theorem map_subfamily_conjugateClass (τ : Equiv.Perm (Fin r)) (p : Path c c')
    (h : P.order c = ν) (h' : P.order c' = ν') :
    (FundamentalGroupoid.map (P.subfamily τ τ.injective)).map (P.conjugateClass p h h') =
      P.conjugateClass (p.map (P.subfamily τ τ.injective).continuous) (ν := τ⁻¹ * ν)
        (ν' := τ⁻¹ * ν') (by rw [order_subfamily, h]) (by rw [order_subfamily, h']) := by
  rw [conjugateClass, Functor.map_comp, Functor.map_comp, Functor.map_inv]
  simp only [map_subfamily_canonicalHom, map_pathHom]
  rfl

end Canon.GluingPattern

end
