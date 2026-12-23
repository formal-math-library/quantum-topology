import Canon.Bordism.Higher.PointEvaluation
import Canon.Lemmas.Supplements.FramedPoints.Opposite
import Canon.Lemmas.Supplements.FramedPoints.Values
import Canon.Lemmas.FurtherNotions.FramedPoints.StrictTheories

/-!
# Theories of framed bordisms in a commutative monoid

A symmetric monoidal functor from the framed bordisms of dimension `n ≥ 1` to a commutative monoid
is determined by its value at the point.

## Main results

* `Supplements.FramedPoints.hom_ext`: two maps of `Γ`-objects that agree at the point are equal.
* `Supplements.FramedPoints.evalPoint_injective`: so are two field theories.
-/

open CategoryTheory Opposite Simplicial Matrix HigherCat

noncomputable section

namespace Supplements.FramedPoints

open HigherBord

variable {r n : ℕ} {M : Type} [AddCommMonoid M]

/-- The value of a disjoint union of framed unit boxes is the sum of their values. -/
theorem value_eq_sum_unitBox [NeZero n]
    (f : PBordFrGamma n n ⟶ (gammaConst n).obj (AddCommMonCat.of M)) {ι : Type*} [Fintype ι]
    {v : ι → Fin r → ℝ} (hv : Function.Injective v) (g : ι → GeneralLinearGroup (Fin n) ℝ)
    {q : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op (zeroIndex n))) _⦋0⦌}
    (hI : q.1.1 = fun _ => IntSimplex.unitFamily 0 0)
    (hG : q.1.2 = fun _ => ⋃ i, strand (extendZero r (v i)) (g i)) :
    value f _ q = ∑ i, value f _ (unitBox (v i) (g i)) := by
  let e := Fintype.equivFin ι
  let p : (((PBordFrGamma n n).obj (Fintype.card ι)).obj (op (zeroIndex n))) _⦋0⦌ :=
    ⟨(fun _ => IntSimplex.unitFamily 0 0,
      fun β => strand (extendZero r (v (e.symm β))) (g (e.symm β))),
      ⟨r, fun β => exists_strand _ _⟩, fun β β' h => by
        refine Set.disjoint_left.2 ?_
        rintro y ⟨z, hz, rfl⟩ ⟨z', hz', h'⟩
        have h1 : z'.1.1.1 = z.1.1.1 := congrArg (fun y => y.1) h'
        exact h (e.symm.injective (hv (extendZero_injective r (hz.1.symm.trans
          (h1.symm.trans hz'.1)))))⟩
  refine (value_eq_sum f p (Prod.ext hI (hG.trans (funext fun _ =>
    (e.symm.surjective.iUnion_comp _).symm)))
      (e := fun β => unitBox (v (e.symm β)) (g (e.symm β))) fun β => rfl).trans
        (e.symm.sum_comp fun i => value f _ (unitBox (v i) (g i)))

/-- An empty bordism has the value zero. -/
theorem value_eq_zero {d : ℕ} (f : PBordFrGamma n d ⟶ (gammaConst d).obj (AddCommMonCat.of M))
    {K : (Fin d → SimplexCategory)ᵒᵖ} {q : (((PBordFrGamma n d).obj (1 : ℕ)).obj K) _⦋0⦌}
    (h : q.1.2 = fun _ => ∅) : value f K q = 0 := by
  let p : (((PBordFrGamma n d).obj (0 : ℕ)).obj K) _⦋0⦌ :=
    ⟨(q.1.1, fun β => β.elim0), ⟨0, fun β => β.elim0⟩, fun β => β.elim0⟩
  exact value_eq_sum f p (Prod.ext rfl (h.trans (funext fun _ => (Set.iUnion_of_empty _).symm)))
    (e := fun β => β.elim0) fun β => β.elim0

/-- The values of the two points are opposite. -/
theorem value_signedPoint_add (f : PBordFrGamma (n + 1) (n + 1) ⟶
    (gammaConst (n + 1)).obj (AddCommMonCat.of M)) :
    value f _ (PBordFrGamma.signedPoint (n + 1) 1) +
      value f _ (PBordFrGamma.signedPoint (n + 1) (-1)) = 0 := by
  obtain ⟨k, w, h0, h1⟩ := exists_bend n
  let K : (Fin (n + 1) → SimplexCategory)ᵒᵖ := op fun i => ⦋k i⦌
  let w' : (((PBordFrGamma (n + 1) (n + 1)).obj (1 : ℕ)).obj K) _⦋0⦌ := w
  let g₀ : K ⟶ op (zeroIndex (n + 1)) := Quiver.Hom.op fun i => SimplexCategory.const ⦋0⦌ ⦋k i⦌ 0
  let g₁ : K ⟶ op (zeroIndex (n + 1)) :=
    Quiver.Hom.op fun i => SimplexCategory.const ⦋0⦌ ⦋k i⦌ (Fin.last (k i))
  have h2 := (value_map f g₀ w').symm.trans (value_eq_zero f h0)
  have h3 : extendZero 1 0 = 0 := funext fun i => by simp [extendZero]
  have h4 := (value_map f g₁ w').symm.trans (value_eq_sum_unitBox f (r := 1) (v := ![0, 1])
    (Fin.cons_injective_iff.2 ⟨by simp, Function.injective_of_subsingleton _⟩)
    ![firstSignMatrix (n + 1) 1, firstSignMatrix (n + 1) (-1)] (congrArg Prod.fst h1)
      ((congrArg Prod.snd h1).trans (funext fun _ => by
        ext z
        simp [Fin.exists_fin_two, h3])))
  rw [Fin.sum_univ_two] at h4
  rw [← unitBox_zero 1 1, ← value_congr f (π₀_mk_unitBox (1 : Fin 1 → ℝ)
    (g := firstSignMatrix (n + 1) (-1)) (ε := -1) (by simp [det_firstSignMatrix]))]
  exact h4.symm.trans h2

/-- **A symmetric monoidal functor from the framed bordisms to a commutative monoid is determined by
its value at the point.** -/
theorem hom_ext {f g : PBordFrGamma (n + 1) (n + 1) ⟶
    (gammaConst (n + 1)).obj (AddCommMonCat.of M)}
    (h : value f _ (PBordFrGamma.point (n + 1)) = value g _ (PBordFrGamma.point (n + 1))) :
    f = g := by
  -- the points of the two signs
  have h1 := signedPoint_one (n + 1)
  have h2 : ∀ ε, value f _ (PBordFrGamma.signedPoint (n + 1) ε) =
      value g _ (PBordFrGamma.signedPoint (n + 1) ε) := fun ε => by
    obtain rfl | rfl := Int.units_eq_one_or ε
    · rwa [h1]
    · have hf := value_signedPoint_add f
      rw [h1, h, ← h1, add_comm] at hf
      exact left_neg_eq_right_neg hf (value_signedPoint_add g)
  -- unit boxes
  have h3 : ∀ (r : ℕ) (v : Fin r → ℝ) (a : GeneralLinearGroup (Fin (n + 1)) ℝ),
      value f _ (unitBox v a) = value g _ (unitBox v a) := fun r v a => by
    obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, 0 < ((ε : ℤ) : ℝ) * (a : Matrix (Fin (n + 1)) _ ℝ).det := by
      obtain h | h := (isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 a.isUnit)).lt_or_gt
      · exact ⟨-1, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩
    rw [value_congr f (π₀_mk_unitBox v hε), value_congr g (π₀_mk_unitBox v hε), h2]
  -- bordisms with one interval in each direction
  have h4 : ∀ q, value f (op (zeroIndex (n + 1))) q = value g (op (zeroIndex (n + 1))) q :=
    fun q => by
    obtain ⟨r, ι, _, v, a, q', hv, hI, hG, h⟩ := exists_unitBoxes q
    rw [value_congr f h, value_congr g h, value_eq_sum_unitBox f hv a hI hG,
      value_eq_sum_unitBox g hv a hI hG]
    exact Finset.sum_congr rfl fun i _ => h3 r (v i) (a i)
  refine NatTrans.ext (funext fun m => NatTrans.ext (funext fun K => ?_))
  refine discrete_hom_ext fun p => funext fun β => ?_
  let v : K ⟶ op (zeroIndex (n + 1)) :=
    Quiver.Hom.op fun i => SimplexCategory.const ⦋0⦌ (K.unop i) 0
  exact (app_eq_value f p β).trans ((value_map f v _).symm.trans
    ((h4 _).trans ((value_map g v _).trans (app_eq_value g p β).symm)))

/-- **A framed field theory with values in a commutative monoid is determined by its value at the
point.** -/
theorem evalPoint_injective (n : ℕ) (M : Type) [AddCommMonoid M] : Function.Injective
    ((PBordFrGamma.evalPoint (n + 1) ((gammaConst (n + 1)).obj (AddCommMonCat.of M))).app
      (op ⦋0⦌)) := fun T T' h => by
  obtain ⟨f, rfl⟩ := FurtherNotions.FramedPoints.exists_ofNatTrans_eq T
  obtain ⟨g, rfl⟩ := FurtherNotions.FramedPoints.exists_ofNatTrans_eq T'
  have key (f : PBordFrGamma (n + 1) (n + 1) ⟶ (gammaConst (n + 1)).obj (AddCommMonCat.of M)) :
      (PBordFrGamma.evalPoint (n + 1) _).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans f) =
        ((f.app (1 : ℕ)).app (op (zeroIndex (n + 1)))).app (op ⦋0⦌)
          (PBordFrGamma.point (n + 1)) := by
    rw [PBordFrGamma.evalPoint, symmMonoidalFun.evalObj_eq]
    exact coherentNat.evalAt_ofNatTrans _ _ _
  rw [hom_ext (congrFun ((key f).symm.trans (h.trans (key g))) 0)]

end Supplements.FramedPoints
