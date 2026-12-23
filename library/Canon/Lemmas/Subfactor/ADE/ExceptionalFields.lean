import Canon.Lemmas.Subfactor.ADE.ArmGraph
import Canon.Lemmas.Subfactor.ADE.TableField

/-!
# The cap-free eigenfunctions of `E₆` and `E₈`

On the tree with arms of `2, 2, 1` edges a table of ten orbits gives a cap-free function on the
closed walks of length `6` with eigenvalue a primitive cube root of unity under rotation. On the
tree with arms of `4, 2, 1` edges a table of eighty-four orbits gives one on the closed walks of
length `10` with eigenvalue a primitive fifth root of unity. The tables solve the linear equations
of the caps and of the rotation, normalised at the climb to the first tip; their checks are done
by evaluation in the kernel.

## Main definitions

* `Subfactor.WalkTable.fieldE6`, `Subfactor.WalkTable.fieldE8`: the functions.
-/

namespace Subfactor

namespace WalkTable

/-- The values at one walk of each orbit, for `E₆`. -/
def treeE6 : Tree :=
  (.node (.node (.node (.node .nil 11094 (1, 0, 0, 0) .nil) 11526 (-1, 0, 0, 0) .nil) 19921
  (1, 1, 0, 0) (.node (.node .nil 19993 (-1, 0, 0, 0) .nil) 20065 (0, -1, 0, 0) .nil)) 20425
  (1, 0, 0, 0) (.node (.node (.node .nil 22513 (-1, -1, 0, 0) .nil) 22585 (1, 1, 0, 0) .nil)
  42212 (0, 1, 0, 0) (.node .nil 42284 (0, -1, 0, 0) .nil)))

/-- The values at one walk of each orbit, for `E₈`. -/
def treeE8 : Tree :=
  (.node (.node (.node (.node (.node (.node (.node .nil 175294088 (1, 0, 0, 0) .nil) 175359624
  (-1, 0, 0, 0) .nil) 323901649 (0, 1, 0, 0) (.node (.node .nil 323909841 (0, -1, 0, 0) .nil)
  328095953 (0, -1, 0, 0) .nil)) 328104145 (0, 1, 0, 0) (.node (.node (.node .nil 328610897
  (1, 1, 1, 1) .nil) 328611025 (-1, -1, -1, -1) .nil) 328612049 (1, 1, 1, 1) (.node .nil
  328620241 (-1, 0, -1, -1) .nil))) 328628433 (0, -1, 0, 0) (.node (.node (.node (.node .nil
  328685777 (1, 0, 1, 1) .nil) 329135185 (-1, -1, -1, -1) .nil) 329135313 (1, 1, 1, 1) (.node
  (.node .nil 329136337 (-1, -1, -1, -1) .nil) 329144529 (1, 1, 1, 1) .nil)) 477219610 (0, 0,
  -1, 0) (.node (.node (.node .nil 477220634 (0, 0, 1, 0) .nil) 477283994 (1, 0, 0, 0) .nil)
  477284122 (-1, 0, 0, 0) (.node .nil 477285146 (1, 0, 1, 0) .nil)))) 477286170 (0, 0, -1, 0)
  (.node (.node (.node (.node (.node .nil 477293338 (-1, 0, -1, 0) .nil) 477349530 (-1, 0, 0,
  0) .nil) 477349658 (1, 0, 0, 0) (.node (.node .nil 477350682 (-1, 0, 0, 0) .nil) 481404570
  (0, 0, 0, -1) .nil)) 481404698 (0, 0, 0, 1) (.node (.node (.node .nil 481412762 (0, 0, 0, 1)
  .nil) 481412890 (0, 0, 0, -1) .nil) 481413914 (-1, 0, 0, 0) (.node .nil 481414938 (1, 0, 0,
  1) .nil))) 481478298 (-1, 0, 0, -1) (.node (.node (.node (.node .nil 481478426 (1, 0, 0, 1)
  .nil) 481480474 (-1, 0, 0, -1) .nil) 481543834 (1, 0, 0, 0) (.node .nil 481543962 (-1, 0, 0,
  0) .nil)) 481544986 (1, 0, 0, 0) (.node (.node (.node .nil 482002586 (1, 0, 0, 1) .nil)
  482002714 (-1, 0, 0, -1) .nil) 482004762 (1, 0, 0, 1) (.node .nil 485598874 (0, 0, 0, 1)
  .nil))))) 485599002 (0, 0, 0, -1) (.node (.node (.node (.node (.node (.node .nil 485607066
  (0, 0, 0, -1) .nil) 485607194 (0, 0, 0, 1) .nil) 485608218 (1, 0, 1, 0) (.node (.node .nil
  485609242 (-1, 0, -1, -1) .nil) 485672602 (0, 0, 0, 1) .nil)) 485672730 (0, 0, 0, -1) (.node
  (.node (.node .nil 485673754 (-1, 0, -1, 0) .nil) 485674778 (1, 0, 1, 1) .nil) 485681946 (1,
  0, 1, 0) (.node .nil 630077667 (0, 0, 1, 0) .nil))) 630085859 (-1, -1, -1, -1) (.node (.node
  (.node (.node .nil 630094051 (1, 1, 0, 1) .nil) 630601955 (1, 1, 0, 1) .nil) 630602083 (-1,
  -1, 0, -1) (.node .nil 630618339 (-1, -1, 0, -1) .nil)) 630618467 (1, 1, 0, 1) (.node (.node
  (.node .nil 631126243 (-1, -1, -1, -1) .nil) 631126371 (0, 1, 0, 1) .nil) 631126499 (1, 0,
  1, 0) (.node .nil 631134435 (1, 1, 1, 1) .nil)))) 631134563 (0, -1, 0, -1) (.node (.node
  (.node (.node (.node .nil 631134691 (-1, 0, -1, 0) .nil) 631135587 (0, 1, 0, 1) .nil)
  634796259 (-1, -1, 0, -1) (.node (.node .nil 634796387 (1, 1, 0, 1) .nil) 634812643 (1, 1,
  0, 1) .nil)) 634812771 (-1, -1, 0, -1) (.node (.node (.node .nil 663632099 (0, 0, -1, 0)
  .nil) 663640291 (1, 0, 1, 1) .nil) 663648483 (-1, 0, 0, -1) (.node .nil 663648611 (1, 0, 0,
  1) .nil))) 664156387 (0, 0, 1, 0) (.node (.node (.node (.node .nil 664156515 (1, 0, 0, 1)
  .nil) 664164579 (-1, 0, -1, -1) .nil) 664164835 (1, 0, 1, 1) (.node .nil 664172771 (1, 0, 0,
  1) .nil)) 664172899 (-1, 0, 0, -1) (.node (.node (.node .nil 664230115 (1, 0, 1, 1) .nil)
  664230371 (-1, 0, -1, -1) .nil) 1018415916 (-1, -1, 0, -1) (.node .nil 1018875692 (-1, 0, 0,
  -1) .nil))))))

/-- Multiplication by a cube root of unity other than `1`, on coefficients. -/
def shiftThree : Coeffs → Coeffs
  | (a, b, c, e) => (c - b, a + e - b, 0, 0)

/-- Multiplication by a fifth root of unity other than `1`, on coefficients. -/
def shiftFive : Coeffs → Coeffs
  | (a, b, c, e) => (-e, a - e, b - e, c - e)

/-- The shift of coefficient triples multiplies the value by the cube root. -/
theorem eval_shiftThree {η : ℂ} (h : η ^ 2 + η + 1 = 0) (c : Coeffs) :
    eval η (shiftThree c) = η * eval η c := by
  obtain ⟨a, b, c, e⟩ := c
  simp only [eval, shiftThree]
  push_cast
  linear_combination (-(b : ℂ) - (c : ℂ) * (η - 1) - (e : ℂ) * (η ^ 2 - η)) * h

/-- The shift of coefficient tuples multiplies the value by the fifth root. -/
theorem eval_shiftFive {η : ℂ} (h : η ^ 4 + η ^ 3 + η ^ 2 + η + 1 = 0) (c : Coeffs) :
    eval η (shiftFive c) = η * eval η c := by
  obtain ⟨a, b, c, e⟩ := c
  simp only [eval, shiftFive]
  push_cast
  linear_combination (-(e : ℂ)) * h

/-- The function of `E₆`. -/
noncomputable def fieldE6 (η : ℂ) : (ZMod 6 → Fin (2 + 2 + 1 + 1)) → ℂ :=
  field η treeE6 shiftThree

/-- The function of `E₈`. -/
noncomputable def fieldE8 (η : ℂ) : (ZMod 10 → Fin (4 + 2 + 1 + 1)) → ℂ :=
  field η treeE8 shiftFive

/-- The table for `E₆` passes all its equations. -/
theorem check_treeE6 : (treeE6.keys.all fun c =>
    check 6 6 treeE6 shiftThree (fun a b => decide (ArmRel 2 2 a b)) 6 c) = true := by
  decide +kernel

/-- The table for `E₈` passes all its equations. -/
theorem check_treeE8 : (treeE8.keys.all fun c =>
    check 8 10 treeE8 shiftFive (fun a b => decide (ArmRel 4 2 a b)) 10 c) = true := by
  decide +kernel

/-- **The function of `E₆` is cap-free.** -/
theorem isCapFree_fieldE6 {η : ℂ} (h : η ^ 2 + η + 1 = 0) :
    CupInsertion.IsCapFree (fun a b : Fin (2 + 2 + 1 + 1) => ArmRel 2 2 a.val b.val)
      (fieldE6 η) η :=
  isCapFree_field (adjB := fun a b => decide (ArmRel 2 2 a b))
    (fun _ _ h => of_decide_eq_true h) (by norm_num)
    (fun h0 => by subst h0; norm_num at h) (eval_shiftThree h)
    fun c hc => List.all_eq_true.mp check_treeE6 c hc

/-- **The function of `E₈` is cap-free.** -/
theorem isCapFree_fieldE8 {η : ℂ} (h : η ^ 4 + η ^ 3 + η ^ 2 + η + 1 = 0) :
    CupInsertion.IsCapFree (fun a b : Fin (4 + 2 + 1 + 1) => ArmRel 4 2 a.val b.val)
      (fieldE8 η) η :=
  isCapFree_field (adjB := fun a b => decide (ArmRel 4 2 a b))
    (fun _ _ h => of_decide_eq_true h) (by norm_num)
    (fun h0 => by subst h0; norm_num at h) (eval_shiftFive h)
    fun c hc => List.all_eq_true.mp check_treeE8 c hc

/-- The function of `E₆` at the climbs to the two tips. -/
theorem fieldE6_climb (η : ℂ) :
    fieldE6 η ![0, 1, 2, 3, 2, 1] = 1 ∧ fieldE6 η ![0, 1, 2, 5, 2, 1] = -1 := by
  constructor <;>
    unfold fieldE6 field <;>
    [rw [show value 6 6 treeE6 shiftThree 6 (code 6 (digits (L := 6) (n := 2 + 2 + 1 + 1)
        (![0, 1, 2, 3, 2, 1] : Fin 6 → Fin 6))) = (1, 0, 0, 0) by decide +kernel];
     rw [show value 6 6 treeE6 shiftThree 6 (code 6 (digits (L := 6) (n := 2 + 2 + 1 + 1)
        (![0, 1, 2, 5, 2, 1] : Fin 6 → Fin 6))) = (-1, 0, 0, 0) by decide +kernel]] <;>
    simp [eval]

/-- The function of `E₈` at the climbs to the two tips. -/
theorem fieldE8_climb (η : ℂ) :
    fieldE8 η ![0, 1, 2, 3, 4, 5, 4, 3, 2, 1] = 1 ∧
      fieldE8 η ![0, 1, 2, 3, 4, 7, 4, 3, 2, 1] = -1 := by
  constructor <;>
    unfold fieldE8 field <;>
    [rw [show value 8 10 treeE8 shiftFive 10 (code 8 (digits (L := 10) (n := 4 + 2 + 1 + 1)
        (![0, 1, 2, 3, 4, 5, 4, 3, 2, 1] : Fin 10 → Fin 8))) = (1, 0, 0, 0) by decide +kernel];
     rw [show value 8 10 treeE8 shiftFive 10 (code 8 (digits (L := 10) (n := 4 + 2 + 1 + 1)
        (![0, 1, 2, 3, 4, 7, 4, 3, 2, 1] : Fin 10 → Fin 8))) = (-1, 0, 0, 0) by decide +kernel]] <;>
    simp [eval]

end WalkTable

end Subfactor
