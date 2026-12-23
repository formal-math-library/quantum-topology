import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.Corner
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.TowerRepresentation

/-!
# Towers modelled on corners of cyclotomic quotients

When three levels of a tower are images of corners of the cyclotomic quotients of `n`, `n + 1` and
`n + 2` strands, modulo the right multiples of central elements, the commutation of strands in the
quotients makes the comparison maps of the tower bijective at a block of the middle level.

## Main statements

* `Canon.KLR.SizeAlgebra.IsCornerModel.commutes_of_ne`: two colours.
* `Canon.KLR.SizeAlgebra.IsCornerModel.commutes_self`: one colour, of index `loopDegree`.
-/

noncomputable section

namespace Canon.KLR.SizeAlgebra

open Canon.TwoKacMoody

universe u v w z

open scoped Classical

variable {K : Type u} [Fintype K] {D : CartanDatum K} {k : Type v} [Field k]
  {P : KLRParameters D k} {n : ℕ} {a : K → Polynomial k}
  {B : Type w} [Ring B] [Algebra k B] {I : Type z} {X' : Type*} [AddCommGroup X']
  {Ca : GeneralizedCartanMatrix I} {R : GeneralizedRootDatum Ca X'}
  {Q : I → I → MvPolynomial (Fin 2) k} {Y : Type*}

/-- Linear maps from the cyclotomic quotients of `n`, `n + 1` and `n + 2` strands that model
three levels of a tower on the corners of `O`, the middle one modulo `Z`, with `μ` over the
block `x`. -/
structure IsCornerModel (T : Tower k B R Q Y) (ι : I → K) (O : Set (List K))
    (Z : Set (CyclotomicAlgebra P (n + 1) a)) (μ : SizeWeight K (n + 1)) (x : Y)
    (p : CyclotomicAlgebra P n a →ₗ[k] B) (q : CyclotomicAlgebra P (n + 1) a →ₗ[k] B)
    (r : CyclotomicAlgebra P (n + 2) a →ₗ[k] B) : Prop where
  q_corner : ∀ u, q (cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O) * u *
    cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O)) = q u
  q_mul : ∀ u v, q (u * cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O) * v) = q u * q v
  q_range : ∀ b, ∃ u, q u = q 1 * b
  q_weight : q (cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ)) = T.block x
  q_shift : ∀ i b,
    q (addStrandQuot P n a b * cyclotomicMk P (n + 1) a (colour P n (ι i))) = T.shift i (p b)
  q_dot : ∀ i (l : ℕ), q (cyclotomicMk P (n + 1) a (X P n ^ l * colour P n (ι i))) =
    q 1 * (T.e i * T.dot i ^ l)
  r_corner : ∀ u, r (cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O) * u *
    cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O)) = r u
  r_mul : ∀ u v, r (u * cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O) * v) = r u * r v
  r_range : ∀ b, ∃ u, r u = r 1 * b
  r_shift : ∀ i u, r (addStrandQuot P (n + 1) a u *
    cyclotomicMk P (n + 2) a (colour P (n + 1) (ι i))) = T.shift i (q u)
  r_dot : ∀ i (l : ℕ), r (cyclotomicMk P (n + 2) a (X P (n + 1) ^ l * colour P (n + 1) (ι i))) =
    r 1 * (T.e i * T.dot i ^ l)
  r_cross : ∀ i j, r (cyclotomicMk P (n + 2) a
    (SizeAlgebra.T P n * colour P n (ι i) * colour P (n + 1) (ι j))) = r 1 * T.cross i j
  q_zero : ∀ z ∈ Z, ∀ u, q (u * z) = 0
  Z_comm : ∀ z ∈ Z, Commute z (cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O))
  q_ker : ∀ u, q u = 0 → cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O) * u *
    cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O) ∈
      Submodule.span k {y | ∃ v, ∃ z ∈ Z, y = v * z}
  r_ker : ∀ i u, u * cyclotomicMk P (n + 2) a (colour P (n + 1) (ι i)) = u → r u = 0 →
    cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O) * u *
    cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O) ∈
      Submodule.span k {y | ∃ W, ∃ z ∈ Z, y = W * addStrandQuot P (n + 1) a z}

/-- A linear map that vanishes on the kernel of another one factors through it. -/
lemma exists_factor {A C V : Type*} [AddCommGroup A] [Module k A] [AddCommGroup C] [Module k C]
    [AddCommGroup V] [Module k V] (f : A →ₗ[k] C) (g : A →ₗ[k] V)
    (h : LinearMap.ker f ≤ LinearMap.ker g) : ∃ L : C →ₗ[k] V, L ∘ₗ f = g := by
  obtain ⟨L, hL⟩ := LinearMap.exists_extend
    ((LinearMap.ker f).liftQ g h ∘ₗ f.quotKerEquivRange.symm.toLinearMap)
  refine ⟨L, LinearMap.ext fun x => ?_⟩
  have hx := LinearMap.congr_fun hL ⟨f x, LinearMap.mem_range_self f x⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
    Submodule.liftQ_apply] at hx
  exact hx

/-- The corner of two adjacent levels meets at the colours of `S`. -/
lemma cyclotomicMk_cornerIdem_mul_colour {S : Set K} {O : Set (List K)} (hO : IsBlindTo S O)
    {c : K} (hc : c ∈ S) :
    addStrandQuot P n a (cyclotomicMk P n a (cornerIdem P n O)) *
        cyclotomicMk P (n + 1) a (colour P n c) =
      cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O) *
        cyclotomicMk P (n + 1) a (colour P n c) := by
  rw [addStrandQuot_mk, ← map_mul, ← map_mul, addStrand_cornerIdem_mul_colour hO hc]

lemma cyclotomicMk_colour_mul_self (b : ℕ) (c : K) :
    cyclotomicMk P (n + 1) a (colour P b c) * cyclotomicMk P (n + 1) a (colour P b c) =
      cyclotomicMk P (n + 1) a (colour P b c) := by
  rw [← map_mul, colour_mul_self]

lemma commute_cyclotomicMk_cornerIdem_colour {O : Set (List K)} (b : ℕ) (c : K) :
    Commute (cyclotomicMk P n a (cornerIdem P n O)) (cyclotomicMk P n a (colour P b c)) :=
  (commute_cornerIdem_colour b c).map (cyclotomicMk P n a)

lemma cyclotomicMk_cornerIdem_mul_self {O : Set (List K)} :
    cyclotomicMk P n a (cornerIdem P n O) * cyclotomicMk P n a (cornerIdem P n O) =
      cyclotomicMk P n a (cornerIdem P n O) := by
  rw [← map_mul, cornerIdem_mul_self]

/-- The diagram of a tensor multiplied on the left. -/
lemma mixedMap_mixedMulLeft (c : CyclotomicAlgebra P (n + 1) a) (t : MixedTensor P n a) :
    mixedMap P n a (mixedMulLeft c t) = addStrandQuot P (n + 1) a c * mixedMap P n a t := by
  induction t using BalancedTensor.induction with
  | zero => simp
  | pure u v =>
    change mixedMap P n a (mixedMulLeft c (mixedTmul P n a u v)) =
      _ * mixedMap P n a (mixedTmul P n a u v)
    rw [mixedMulLeft_tmul, mixedMap_tmul, mixedMap_tmul, map_mul]
    simp only [mul_assoc]
  | add s t hs ht => simp only [map_add, mul_add, hs, ht]

variable (P n a) in
/-- Fixing the weight, the colours and both corners of a tensor. -/
def cornerProj (O : Set (List K)) (μ : SizeWeight K (n + 1)) (c d : K) :
    MixedTensor P n a →ₗ[k] MixedTensor P n a :=
  mixedProj P n a μ c d ∘ₗ mixedMulLeft (cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O)) ∘ₗ
    mixedMulRight P n a (cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O))

lemma cornerProj_tmul (O : Set (List K)) (μ : SizeWeight K (n + 1)) (c d : K)
    (u v : CyclotomicAlgebra P (n + 1) a) :
    cornerProj P n a O μ c d (mixedTmul P n a u v) =
      mixedTmul P n a (cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ) *
          (cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O) * u *
            cyclotomicMk P (n + 1) a (colour P n d)))
        (cyclotomicMk P (n + 1) a (colour P n c) *
          (v * cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O))) := rfl

lemma mixedProj_cornerProj (O : Set (List K)) (μ : SizeWeight K (n + 1)) (c d : K)
    (t : MixedTensor P n a) :
    mixedProj P n a μ c d (cornerProj P n a O μ c d t) = cornerProj P n a O μ c d t :=
  mixedProj_mixedProj μ c d _

/-- A pure tensor of two factors in the corners. -/
structure IsCornerPair (O : Set (List K)) (μ : SizeWeight K (n + 1)) (c d : K)
    (U V : CyclotomicAlgebra P (n + 1) a) : Prop where
  weight : cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ) * U = U
  left : cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O) * U = U
  below : U * cyclotomicMk P (n + 1) a (addStrand P n (cornerIdem P n O)) = U
  colour_below : U * cyclotomicMk P (n + 1) a (colour P n d) = U
  above : cyclotomicMk P (n + 1) a (addStrand P n (cornerIdem P n O)) * V = V
  colour_above : cyclotomicMk P (n + 1) a (colour P n c) * V = V
  right : V * cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O) = V

section pair

variable {S : Set K} {O : Set (List K)} (hO : IsBlindTo S O) {μ : SizeWeight K (n + 1)} {c d : K}
  {U V : CyclotomicAlgebra P (n + 1) a}

include hO in
lemma IsCornerPair.mul_corner (h : IsCornerPair O μ c d U V) (hd : d ∈ S) :
    U * cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O) = U := by
  conv_lhs => rw [← h.colour_below]
  rw [mul_assoc, ← (commute_cyclotomicMk_cornerIdem_colour n d).eq,
    ← cyclotomicMk_cornerIdem_mul_colour hO hd, ← mul_assoc, addStrandQuot_mk, h.below,
    h.colour_below]

include hO in
lemma IsCornerPair.corner_mul (h : IsCornerPair O μ c d U V) (hc : c ∈ S) :
    cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O) * V = V := by
  conv_lhs => rw [← h.colour_above]
  rw [← mul_assoc, ← cyclotomicMk_cornerIdem_mul_colour hO hc, mul_assoc, h.colour_above,
    addStrandQuot_mk, h.above]

/-- The corner of two factors. -/
lemma isCornerPair_sandwich (u v : CyclotomicAlgebra P (n + 1) a) :
    IsCornerPair O μ c d
      (cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ) *
        (cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O) *
          (u * cyclotomicMk P (n + 1) a (colour P n d) *
            cyclotomicMk P (n + 1) a (addStrand P n (cornerIdem P n O)))))
      (cyclotomicMk P (n + 1) a (addStrand P n (cornerIdem P n O)) *
        (cyclotomicMk P (n + 1) a (colour P n c) * v *
          cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O))) where
  weight := by rw [← mul_assoc, cyclotomicMk_weightIdem_mul_self]
  left := by
    rw [← mul_assoc, ← (commute_cyclotomicMk_weightIdem μ _).eq, mul_assoc, ← mul_assoc
      (cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O)) (cyclotomicMk _ _ _ _),
      cyclotomicMk_cornerIdem_mul_self]
  below := by
    simp only [mul_assoc]
    rw [← map_mul (cyclotomicMk P (n + 1) a) (addStrand P n _), ← map_mul (addStrand P n),
      cornerIdem_mul_self]
  colour_below := by
    simp only [mul_assoc]
    rw [← addStrandQuot_mk, (commute_addStrandQuot_colour _ d).eq,
      ← mul_assoc (cyclotomicMk P (n + 1) a (colour P n d)) (cyclotomicMk _ _ _ _),
      cyclotomicMk_colour_mul_self]
  above := by
    rw [← mul_assoc, ← map_mul, ← map_mul, cornerIdem_mul_self]
  colour_above := by
    rw [← addStrandQuot_mk, ← mul_assoc, ← (commute_addStrandQuot_colour _ c).eq, mul_assoc,
      ← mul_assoc _ (_ * v), ← mul_assoc _ _ v, cyclotomicMk_colour_mul_self]
  right := by
    simp only [mul_assoc, cyclotomicMk_cornerIdem_mul_self]

include hO in
/-- Corner pairs span the corner of the tensors. -/
lemma cornerProj_mem_span (hd : d ∈ S) (t : MixedTensor P n a) :
    cornerProj P n a O μ c d t ∈
      Submodule.span k {s | ∃ U V, IsCornerPair O μ c d U V ∧ s = mixedTmul P n a U V} := by
  induction t using BalancedTensor.induction with
  | zero => rw [map_zero]; exact zero_mem _
  | pure u v =>
    change cornerProj P n a O μ c d (mixedTmul P n a u v) ∈ _
    obtain ⟨u, rfl⟩ := cyclotomicMk_surjective u
    have hid : cornerProj P n a O μ c d (mixedTmul P n a (cyclotomicMk P (n + 1) a u) v) =
        cornerProj P n a O μ c d (mixedTmul P n a
          (cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O * (u * colour P n d))) v) := by
      rw [cornerProj_tmul, cornerProj_tmul, map_mul (cyclotomicMk P (n + 1) a),
        map_mul (cyclotomicMk P (n + 1) a)]
      congr 3
      simp only [← mul_assoc, cyclotomicMk_cornerIdem_mul_self]
      rw [mul_assoc _ (cyclotomicMk P (n + 1) a (colour P n d)) (cyclotomicMk _ _ _ _),
        cyclotomicMk_colour_mul_self]
    rw [hid]
    have hu := mixedTmul_mem_span_corner (a := a) hO hd u v
    generalize mixedTmul P n a (cyclotomicMk P (n + 1) a
      (cornerIdem P (n + 1) O * (u * colour P n d))) v = w at hu ⊢
    induction hu using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨u', v', rfl⟩ := hs
      refine Submodule.subset_span ⟨_, _, isCornerPair_sandwich
        (cyclotomicMk P (n + 1) a u') v', ?_⟩
      rw [cornerProj_tmul, map_mul (cyclotomicMk P (n + 1) a), map_mul (cyclotomicMk P (n + 1) a),
        map_mul (cyclotomicMk P (n + 1) a)]
      refine congrArg₂ (fun y z => mixedTmul P n a y z) ?_ ?_
      · simp only [← mul_assoc, cyclotomicMk_cornerIdem_mul_self]
        rw [mul_assoc _ (cyclotomicMk P (n + 1) a (addStrand P n _)), ← addStrandQuot_mk,
          (commute_addStrandQuot_colour _ d).eq, ← mul_assoc,
          mul_assoc _ (cyclotomicMk P (n + 1) a (colour P n d)) (cyclotomicMk _ _ _ _),
          cyclotomicMk_colour_mul_self]
      · simp only [← mul_assoc]
        rw [← addStrandQuot_mk, (commute_addStrandQuot_colour _ c).eq]
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul l y _ hy => rw [map_smul]; exact Submodule.smul_mem _ l hy
  | add s t hs ht => rw [map_add]; exact add_mem hs ht

/-- A corner pair is fixed. -/
lemma IsCornerPair.cornerProj_eq (h : IsCornerPair O μ c d U V) :
    cornerProj P n a O μ c d (mixedTmul P n a U V) = mixedTmul P n a U V := by
  rw [cornerProj_tmul, h.left, h.colour_below, h.weight, h.right, h.colour_above]

end pair

section corners

variable {S : Set K} {O : Set (List K)}

/-- Old diagrams in the corner below a strand of a colour in `S` are in the corner. -/
lemma addStrandQuot_cornerIdem_mul_colour (hO : IsBlindTo S O) {c : K} (hc : c ∈ S)
    (X : CyclotomicAlgebra P (n + 1) a) :
    addStrandQuot P n a (cyclotomicMk P n a (cornerIdem P n O)) *
        (cyclotomicMk P (n + 1) a (colour P n c) * X) =
      cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O) *
        (cyclotomicMk P (n + 1) a (colour P n c) * X) := by
  rw [← mul_assoc, cyclotomicMk_cornerIdem_mul_colour hO hc, mul_assoc]

/-- A colour lets the corner below through. -/
lemma colour_mul_addStrandQuot_cornerIdem (hO : IsBlindTo S O) {c : K} (hc : c ∈ S) :
    cyclotomicMk P (n + 1) a (colour P n c) *
        addStrandQuot P n a (cyclotomicMk P n a (cornerIdem P n O)) =
      cyclotomicMk P (n + 1) a (colour P n c) *
        cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O) := by
  rw [← (commute_addStrandQuot_colour _ c).eq, cyclotomicMk_cornerIdem_mul_colour hO hc,
    (commute_cyclotomicMk_cornerIdem_colour n c).eq]

/-- Elements of the corner on dots. -/
lemma addStrandQuot_corner_mul_dots (hO : IsBlindTo S O) {c : K} (hc : c ∈ S) (l : ℕ)
    (u : CyclotomicAlgebra P (n + 1) a) :
    addStrandQuot P (n + 1) a (cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O) * u *
          cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O)) *
        cyclotomicMk P (n + 2) a (SizeAlgebra.X P (n + 1) ^ l * colour P (n + 1) c) =
      cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O) * (addStrandQuot P (n + 1) a u *
          cyclotomicMk P (n + 2) a (SizeAlgebra.X P (n + 1) ^ l * colour P (n + 1) c)) *
        cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O) := by
  set ε := cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O)
  set C := cyclotomicMk P (n + 2) a (colour P (n + 1) c)
  set L := cyclotomicMk P (n + 2) a (SizeAlgebra.X P (n + 1) ^ l)
  have hX : cyclotomicMk P (n + 2) a (SizeAlgebra.X P (n + 1) ^ l * colour P (n + 1) c) =
      C * L := by
    rw [← map_mul, ((commute_X_colour (n + 1) (n + 1) c).pow_left l).eq]
  have hL : Commute (cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O)) L :=
    ((commute_cornerIdem_X (n + 1)).pow_right l).map (cyclotomicMk P (n + 2) a)
  have hC : ∀ x, addStrandQuot P (n + 1) a x * C = C * addStrandQuot P (n + 1) a x :=
    fun x => (commute_addStrandQuot_colour x c).eq
  calc addStrandQuot P (n + 1) a (ε * u * ε) *
        cyclotomicMk P (n + 2) a (SizeAlgebra.X P (n + 1) ^ l * colour P (n + 1) c)
      = addStrandQuot P (n + 1) a ε * (C * (addStrandQuot P (n + 1) a u *
          (addStrandQuot P (n + 1) a ε * L))) := by
        rw [hX, map_mul, map_mul, ← mul_assoc, mul_assoc _ (addStrandQuot P (n + 1) a ε) C, hC ε]
        simp only [← mul_assoc]
        rw [mul_assoc _ (addStrandQuot P (n + 1) a u) C, hC u, ← mul_assoc]
    _ = cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O) * (addStrandQuot P (n + 1) a u *
          (C * addStrandQuot P (n + 1) a ε * L)) := by
        rw [addStrandQuot_cornerIdem_mul_colour hO hc, ← mul_assoc C, ← hC u]
        simp only [mul_assoc]
    _ = _ := by
        rw [colour_mul_addStrandQuot_cornerIdem hO hc, mul_assoc C, hL.eq, hX]
        simp only [mul_assoc]

/-- The weight below a colour in `S` passes the idempotent. -/
lemma commute_weight_colour_cornerIdem (hO : IsBlindTo S O) (μ : SizeWeight K (n + 1)) {c : K}
    (hc : c ∈ S) :
    Commute (addStrandQuot P (n + 1) a (cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ)) *
        cyclotomicMk P (n + 2) a (colour P (n + 1) c))
      (cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O)) := by
  rw [Commute, SemiconjBy, mul_assoc, ← (commute_cyclotomicMk_cornerIdem_colour _ _).eq,
    ← cyclotomicMk_cornerIdem_mul_colour hO hc, ← mul_assoc, ← map_mul,
    (commute_cyclotomicMk_weightIdem μ _).eq, map_mul, mul_assoc,
    (commute_addStrandQuot_colour _ c).eq, ← mul_assoc,
    cyclotomicMk_cornerIdem_mul_colour hO hc, mul_assoc]

/-- The diagram of a tensor in the corner is the corner of its diagram. -/
lemma mixedMap_cornerProj (hO : IsBlindTo S O) (μ : SizeWeight K (n + 1)) {c d : K} (hc : c ∈ S)
    (hd : d ∈ S) (t : MixedTensor P n a) :
    mixedMap P n a (cornerProj P n a O μ c d t) =
      cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O) *
          sandwichQuot P n a μ c d (mixedMap P n a t) *
        cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O) := by
  rw [cornerProj, LinearMap.comp_apply, LinearMap.comp_apply, mixedMap_mixedProj,
    mixedMap_mixedMulLeft, mixedMap_mixedMulRight]
  simp only [sandwichQuot, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  generalize mixedMap P n a t = W
  set A := addStrandQuot P (n + 1) a (cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ))
  set ε := cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O)
  set E := addStrandQuot P (n + 1) a (cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O))
  set C := cyclotomicMk P (n + 2) a (colour P (n + 1) c)
  set C' := cyclotomicMk P (n + 2) a (colour P (n + 1) d)
  have h1 : C * E = C * ε := colour_mul_addStrandQuot_cornerIdem hO hc
  have h2 : E * C' = C' * ε := by
    rw [cyclotomicMk_cornerIdem_mul_colour hO hd,
      (commute_cyclotomicMk_cornerIdem_colour _ _).eq]
  have hA : A * C * ε = ε * (A * C) := commute_weight_colour_cornerIdem hO μ hc
  calc A * (C * (E * (W * E) * C')) = A * (C * E) * W * (E * C') := by simp only [mul_assoc]
    _ = A * C * ε * W * (C' * ε) := by rw [h1, h2, ← mul_assoc A]
    _ = ε * (A * (C * (W * C'))) * ε := by rw [hA]; simp only [mul_assoc]

/-- The diagram of a tensor in the corner ends in its colour. -/
lemma mixedMap_cornerProj_mul_colour (μ : SizeWeight K (n + 1)) {c d : K} (hc : c ∈ S) (hd : d ∈ S)
    (hO : IsBlindTo S O) (t : MixedTensor P n a) :
    mixedMap P n a (cornerProj P n a O μ c d t) *
        cyclotomicMk P (n + 2) a (colour P (n + 1) d) =
      mixedMap P n a (cornerProj P n a O μ c d t) := by
  rw [mixedMap_cornerProj hO μ hc hd]
  simp only [sandwichQuot, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    mul_assoc]
  rw [(commute_cyclotomicMk_cornerIdem_colour (n + 1) d).eq,
    ← mul_assoc (cyclotomicMk P (n + 2) a (colour P (n + 1) d)) (cyclotomicMk P (n + 2) a _),
    ← map_mul (cyclotomicMk P (n + 2) a) (colour P (n + 1) d), colour_mul_self]

/-- The counits of a tensor in the corner are the corners of its counits. -/
lemma dottedCounit_cornerProj (μ : SizeWeight K (n + 1)) (c d i : K) (l : ℕ)
    (t : MixedTensor P n a) :
    dottedCounit P n a i l (cornerProj P n a O μ c d t) =
      cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O) *
          dottedCounit P n a i l (mixedProj P n a μ c d t) *
        cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O) := by
  rw [cornerProj, LinearMap.comp_apply, LinearMap.comp_apply, mixedProj_mixedMulLeft,
    mixedProj_mixedMulRight, dottedCounit_mixedMulLeft, dottedCounit_mixedMulRight, mul_assoc]

end corners

namespace IsCornerModel

variable {T : Tower k B R Q Y} {ι : I → K} {O : Set (List K)} {S : Set K}
  {Z : Set (CyclotomicAlgebra P (n + 1) a)} {μ : SizeWeight K (n + 1)} {x : Y}
  {p : CyclotomicAlgebra P n a →ₗ[k] B} {q : CyclotomicAlgebra P (n + 1) a →ₗ[k] B}
  {r : CyclotomicAlgebra P (n + 2) a →ₗ[k] B} (M : IsCornerModel T ι O Z μ x p q r)
include M

lemma q_corner_left (u : CyclotomicAlgebra P (n + 1) a) :
    q (cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O) * u) = q u := by
  rw [← M.q_corner, ← M.q_corner u]
  simp only [← mul_assoc, cyclotomicMk_cornerIdem_mul_self]

lemma q_corner_right (u : CyclotomicAlgebra P (n + 1) a) :
    q (u * cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O)) = q u := by
  rw [← M.q_corner, ← M.q_corner u]
  simp only [mul_assoc, cyclotomicMk_cornerIdem_mul_self]

lemma r_corner_left (u : CyclotomicAlgebra P (n + 2) a) :
    r (cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O) * u) = r u := by
  rw [← M.r_corner, ← M.r_corner u]
  simp only [← mul_assoc, cyclotomicMk_cornerIdem_mul_self]

lemma r_corner_right (u : CyclotomicAlgebra P (n + 2) a) :
    r (u * cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O)) = r u := by
  rw [← M.r_corner, ← M.r_corner u]
  simp only [mul_assoc, cyclotomicMk_cornerIdem_mul_self]

lemma q_mul_one (u : CyclotomicAlgebra P (n + 1) a) : q u * q 1 = q u := by
  rw [← M.q_mul, mul_one, M.q_corner_right]

lemma r_mul_one (u : CyclotomicAlgebra P (n + 2) a) : r u * r 1 = r u := by
  rw [← M.r_mul, mul_one, M.r_corner_right]

lemma q_mul_colour (u : CyclotomicAlgebra P (n + 1) a) (c : K) :
    q (u * cyclotomicMk P (n + 1) a (colour P n c)) =
      q u * q (cyclotomicMk P (n + 1) a (colour P n c)) := by
  rw [← M.q_mul, mul_assoc, (commute_cyclotomicMk_cornerIdem_colour n c).eq, ← mul_assoc,
    M.q_corner_right]

lemma q_colour_mul (u : CyclotomicAlgebra P (n + 1) a) (c : K) :
    q (cyclotomicMk P (n + 1) a (colour P n c) * u) =
      q (cyclotomicMk P (n + 1) a (colour P n c)) * q u := by
  rw [← M.q_mul, ← (commute_cyclotomicMk_cornerIdem_colour n c).eq, mul_assoc, M.q_corner_left]

lemma q_colour_sq (c : K) : q (cyclotomicMk P (n + 1) a (colour P n c)) *
    q (cyclotomicMk P (n + 1) a (colour P n c)) = q (cyclotomicMk P (n + 1) a (colour P n c)) := by
  rw [← M.q_mul_colour, cyclotomicMk_colour_mul_self]

lemma q_colour (i : I) :
    q (cyclotomicMk P (n + 1) a (colour P n (ι i))) = q 1 * T.e i ∧
      q (cyclotomicMk P (n + 1) a (colour P n (ι i))) = T.shift i (p 1) :=
  ⟨by simpa using M.q_dot i 0, by simpa using M.q_shift i 1⟩

lemma q_weightIdem_mul (u : CyclotomicAlgebra P (n + 1) a) :
    q (cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ) * u) = T.block x * q u := by
  rw [← M.q_weight, ← M.q_mul,
      (commute_cyclotomicMk_weightIdem μ (cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O))).eq,
      mul_assoc,
    M.q_corner_left]

variable {i j : I} {V : Type w} [AddCommGroup V] [Module k V]

/-- Pairings see only the block and the colours. -/
lemma exists_eq (b b' : B) : ∃ u v, ∀ β : B →ₗ[k] B →ₗ[k] V, T.IsPairing i j x β → β b b' = β
    (q (cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ) * u *
      cyclotomicMk P (n + 1) a (colour P n (ι i))))
    (q (cyclotomicMk P (n + 1) a (colour P n (ι j)) * v)) := by
  obtain ⟨u, hu⟩ := M.q_range b
  obtain ⟨v, hv⟩ := M.q_range b'
  refine ⟨u, v, fun β hβ => ?_⟩
  have hone : T.block x * q 1 = T.block x := by rw [← M.q_weight, M.q_mul_one]
  rw [M.q_mul_colour, M.q_weightIdem_mul, hu, ← mul_assoc, hone, M.q_colour_mul, hv,
    ← mul_assoc (q (cyclotomicMk _ _ _ _)), M.q_mul_one, (M.q_colour j).2, ← hβ.balanced,
    mul_assoc, ← (M.q_colour i).2, M.q_colour_sq, (M.q_colour i).1, ← mul_assoc (T.block x * b),
    T.block_comm, mul_assoc b, hone, ← T.block_comm, hβ.mul_e, hβ.block_mul]

variable (hO : IsBlindTo S O) (hι : ∀ i, ι i ∈ S)
include hO hι

lemma r_colour_sandwich (i j : I) (W : CyclotomicAlgebra P (n + 2) a) :
    r (sandwichQuot P n a μ (ι j) (ι i) W) = T.shift j (T.block x) * r W * T.e i := by
  have hcomm : ∀ c, Commute (cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O)) (cyclotomicMk P (n
      + 2) a (colour P (n + 1) c)) := fun c =>
    commute_cyclotomicMk_cornerIdem_colour (n + 1) c
  have hJ : r (cyclotomicMk P (n + 2) a (colour P (n + 1) (ι i))) = r 1 * T.e i := by
    simpa using M.r_dot i 0
  have h1 : r (W * cyclotomicMk P (n + 2) a (colour P (n + 1) (ι i))) = r W * T.e i := by
    rw [← M.r_mul_one W, mul_assoc (r W), ← hJ, ← M.r_mul,
        mul_assoc W (cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O)), (hcomm (ι i)).eq,
      ← mul_assoc W, M.r_corner_right]
  set A := addStrandQuot P (n + 1) a (cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ)) *
    cyclotomicMk P (n + 2) a (colour P (n + 1) (ι j)) with hA
  have hA' : A * (cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O)) =
      (cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O)) * A :=
      commute_weight_colour_cornerIdem hO μ (hι j)
  have hW : sandwichQuot P n a μ (ι j) (ι i) W =
      A * (W * cyclotomicMk P (n + 2) a (colour P (n + 1) (ι i))) := by rw [hA, mul_assoc]; rfl
  rw [hW, ← M.r_corner_left (A * _), ← mul_assoc, ← hA', M.r_mul, h1, hA, M.r_shift, M.q_weight,
    mul_assoc (T.shift j _)]

/-- The diagram of a corner pair in the tower. -/
lemma r_mixedMap_pair {U W : CyclotomicAlgebra P (n + 1) a}
    (h : IsCornerPair O μ (ι j) (ι i) U W) :
    r (mixedMap P n a (mixedTmul P n a U W)) =
      T.shift j (q U) * T.cross j i * T.shift i (q W) := by
  have hcomm : ∀ b c, Commute (cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O)) (cyclotomicMk P
      (n + 2) a (colour P b c)) := fun b c =>
    commute_cyclotomicMk_cornerIdem_colour b c
  set cI := cyclotomicMk P (n + 2) a (colour P (n + 1) (ι j)) with hcI
  set cJ := cyclotomicMk P (n + 2) a (colour P (n + 1) (ι i)) with hcJ
  set dI := addStrandQuot P (n + 1) a (cyclotomicMk P (n + 1) a (colour P n (ι j))) with hdI
  set dJ := addStrandQuot P (n + 1) a (cyclotomicMk P (n + 1) a (colour P n (ι i))) with hdJ
  set Tn := cyclotomicMk P (n + 2) a (SizeAlgebra.T P n) with hTn
  have hd : ∀ c, addStrandQuot P (n + 1) a (cyclotomicMk P (n + 1) a (colour P n c)) =
      cyclotomicMk P (n + 2) a (colour P n c) := fun c => by
    rw [addStrandQuot_mk, addStrand_colour (Nat.lt_succ_self n)]
  have hTJ : Tn * cJ = dJ * Tn := by
    rw [hTn, hcJ, hdJ, hd, ← map_mul, ← map_mul, T_mul_colour (by omega), Equiv.swap_apply_right]
  have hTI : Tn * dI = cI * Tn := by
    rw [hTn, hcI, hdI, hd, ← map_mul, ← map_mul, T_mul_colour (by omega), Equiv.swap_apply_left]
  have e1 : addStrandQuot P (n + 1) a U * cI *
      (cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O)) = addStrandQuot P (n + 1) a U * cI := by
    rw [hcI, mul_assoc, ← (hcomm _ _).eq, ← cyclotomicMk_cornerIdem_mul_colour hO (hι j),
      ← mul_assoc, ← map_mul, h.mul_corner hO (hι i)]
  have e2 : (cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O)) * (addStrandQuot P (n + 1) a W *
      cJ) = addStrandQuot P (n + 1) a W * cJ := by
    rw [hcJ, (commute_addStrandQuot_colour W (ι i)).eq,
        ← mul_assoc (cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O)),
      ← cyclotomicMk_cornerIdem_mul_colour hO (hι i), mul_assoc,
      ← (commute_addStrandQuot_colour W (ι i)).eq, ← mul_assoc, ← map_mul,
      h.corner_mul hO (hι j)]
  have hcross : cyclotomicMk P (n + 2) a (SizeAlgebra.T P n * colour P n (ι j) *
      colour P (n + 1) (ι i)) = Tn * dI * cJ := by
    rw [hdI, hd, map_mul, map_mul]
  have hprod : mixedMap P n a (mixedTmul P n a U W) =
      addStrandQuot P (n + 1) a U * cI * (cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O)) *
          (Tn * dI * cJ) * (cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O)) *
        (addStrandQuot P (n + 1) a W * cJ) := by
    have hWJ : cJ * (addStrandQuot P (n + 1) a W * cJ) = cJ * addStrandQuot P (n + 1) a W := by
      rw [hcJ, (commute_addStrandQuot_colour W (ι i)).eq, ← mul_assoc,
        cyclotomicMk_colour_mul_self]
    calc mixedMap P n a (mixedTmul P n a U W)
        = addStrandQuot P (n + 1) a U * dJ * Tn * (dI * addStrandQuot P (n + 1) a W) := by
          rw [mixedMap_tmul, hdJ, hdI, ← map_mul, ← map_mul, h.colour_below, h.colour_above]
      _ = addStrandQuot P (n + 1) a U * (Tn * dI) * (cJ * addStrandQuot P (n + 1) a W) := by
          have hdc : Commute cJ dI :=
            (commute_addStrandQuot_colour (cyclotomicMk P (n + 1) a (colour P n (ι j))) (ι i)).symm
          rw [mul_assoc _ dJ, ← hTJ, mul_assoc (addStrandQuot P (n + 1) a U),
            mul_assoc (addStrandQuot P (n + 1) a U)]
          simp only [mul_assoc]
          rw [← mul_assoc cJ dI, hdc.eq, mul_assoc]
      _ = addStrandQuot P (n + 1) a U * cI * (Tn * dI) *
            (cJ * (addStrandQuot P (n + 1) a W * cJ)) := by
          rw [hWJ, hTI, mul_assoc (addStrandQuot P (n + 1) a U) cI, ← mul_assoc cI cI, hcI,
            cyclotomicMk_colour_mul_self]
      _ = _ := by
          rw [e1]
          simp only [mul_assoc, e2]
  rw [hprod, M.r_mul, M.r_mul, ← hcross, M.r_cross, ← mul_assoc, M.r_mul_one, hcI, hcJ, M.r_shift,
    M.r_shift]

omit hO hι in
/-- A colour in the middle level pairs two corners. -/
lemma q_mul_mul {U W u : CyclotomicAlgebra P (n + 1) a} (hU : U *
    (cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O)) =
    U) (hW : (cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O)) * W = W) :
    q (U * u * W) = q U * q u * q W := by
  rw [mul_assoc (q U), ← M.q_mul, mul_assoc u, hW, ← M.q_mul, hU, mul_assoc]

/-- The counit of a corner pair in the tower. -/
lemma q_dottedCounit_pair {U W : CyclotomicAlgebra P (n + 1) a}
    (h : IsCornerPair O μ (ι i) (ι i) U W) (l : ℕ) :
    q (dottedCounit P n a (ι i) l (mixedTmul P n a U W)) =
      q U * (T.e i * T.dot i ^ l) * q W := by
  rw [dottedCounit_tmul, M.q_mul_mul (h.mul_corner hO (hι i)) (h.corner_mul hO (hι i)),
    M.q_dot, ← mul_assoc (q U), M.q_mul_one]

omit hO hι in
/-- A dotted strand beside an element in the tower. -/
lemma r_dots (l : ℕ) (u : CyclotomicAlgebra P (n + 1) a) :
    r (addStrandQuot P (n + 1) a u *
        cyclotomicMk P (n + 2) a (SizeAlgebra.X P (n + 1) ^ l * colour P (n + 1) (ι i))) =
      T.shift i (q u) * T.dot i ^ l := by
  set C := cyclotomicMk P (n + 2) a (colour P (n + 1) (ι i)) with hC
  set D' := cyclotomicMk P (n + 2) a (SizeAlgebra.X P (n + 1) ^ l * colour P (n + 1) (ι i))
    with hD
  have hCD : C * D' = D' := by
    rw [hC, hD, ← map_mul, ← mul_assoc,
      ← ((commute_X_colour (n + 1) (n + 1) (ι i)).pow_left l).eq, mul_assoc, colour_mul_self]
  have hDε : Commute (cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O)) D' :=
    (((commute_cornerIdem_X (n + 1)).pow_right l).mul_right
      (commute_cornerIdem_colour (n + 1) (ι i))).map (cyclotomicMk P (n + 2) a)
  rw [← M.r_corner_right (addStrandQuot P (n + 1) a u * D'), ← hCD, mul_assoc _ (C * D'),
    mul_assoc C, ← hDε.eq, ← mul_assoc, ← mul_assoc, M.r_mul, M.r_shift, M.r_dot, ← mul_assoc,
    ← M.r_shift, M.r_mul_one, M.r_shift, ← mul_assoc, T.shift_mul_e]

omit hO hι in
/-- The block is an idempotent. -/
lemma block_mul_self : T.block x * T.block x = T.block x := by
  conv_lhs => arg 2; rw [← M.q_weight]
  rw [← M.q_weightIdem_mul, cyclotomicMk_weightIdem_mul_self, M.q_weight]

omit hO hι in
lemma q_mul_weight (u : CyclotomicAlgebra P (n + 1) a) :
    q (u * cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ)) = T.block x * q u := by
  rw [← (commute_cyclotomicMk_weightIdem μ u).eq, M.q_weightIdem_mul]

omit hO hι in
/-- A preimage of an element of the block. -/
lemma exists_weight_eq (b : B) : ∃ u : CyclotomicAlgebra P (n + 1) a,
    u * cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ) = u ∧ q u = T.block x * b := by
  obtain ⟨u, hu⟩ := M.q_range b
  refine ⟨u * cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ),
    by rw [mul_assoc, cyclotomicMk_weightIdem_mul_self], ?_⟩
  rw [M.q_mul_weight, hu, ← mul_assoc, ← M.q_weight, M.q_mul_one]

omit hO hι in
/-- The right end of the colours and weight, twice. -/
lemma proj_proj (i j : I) (P' : B) :
    T.shift j (T.block x) * (T.shift j (T.block x) * P' * T.e i) * T.e i =
      T.shift j (T.block x) * P' * T.e i := by
  simp only [← mul_assoc]
  rw [← map_mul, M.block_mul_self, mul_assoc _ (T.e i) (T.e i), T.e_mul_e]

omit hO hι in
/-- A corner pair of the block is fixed by the weight and the colours in the tower. -/
lemma proj_pair {U W : CyclotomicAlgebra P (n + 1) a}
    (h : IsCornerPair O μ (ι j) (ι i) U W) :
    T.shift j (T.block x) * (T.shift j (q U) * T.cross j i * T.shift i (q W)) * T.e i =
      T.shift j (q U) * T.cross j i * T.shift i (q W) := by
  simp only [← mul_assoc]
  rw [← map_mul, ← M.q_weightIdem_mul, h.weight, mul_assoc _ (T.shift i _) (T.e i),
    T.shift_mul_e]

/-- A preimage of an element with fixed weight and colours. -/
lemma exists_sandwich_eq (i j : I) (P' : B) : ∃ W : CyclotomicAlgebra P (n + 2) a,
    r (sandwichQuot P n a μ (ι j) (ι i) W) = T.shift j (T.block x) * P' * T.e i := by
  obtain ⟨W, hW⟩ := M.r_range P'
  refine ⟨W, ?_⟩
  rw [M.r_colour_sandwich hO hι, hW, ← mul_assoc, ← M.q_weight, ← M.r_shift, M.r_mul_one]

/-- A pairing is the pullback of a form on the tensors. -/
lemma exists_pull {β : B →ₗ[k] B →ₗ[k] V} (hβ : T.IsPairing i j x β) :
    ∃ (h : CyclotomicAlgebra P (n + 1) a →ₗ[k] CyclotomicAlgebra P (n + 1) a →ₗ[k] V)
      (hbal : ∀ (u : CyclotomicAlgebra P (n + 1) a) (b : SizeAlgebra P n)
        (v : CyclotomicAlgebra P (n + 1) a),
        h (u * cyclotomicMk P (n + 1) a
            (addStrand P n (cornerIdem P n O * b * cornerIdem P n O))) v =
          h u (cyclotomicMk P (n + 1) a
            (addStrand P n (cornerIdem P n O * b * cornerIdem P n O)) * v)),
      (∀ z ∈ Z, ∀ u v, h u (v * z) = 0) ∧ ∀ U W, IsCornerPair O μ (ι j) (ι i) U W →
        pullTensor h hO (hι i) hbal (hι j) (mixedTmul P n a U W) = β (q U) (q W) := by
  set cI := cyclotomicMk P (n + 1) a (colour P n (ι j)) with hcI
  set cJ := cyclotomicMk P (n + 1) a (colour P n (ι i)) with hcJ
  set e := cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ) with he
  let h := β.compl₁₂ (q ∘ₗ LinearMap.mulLeft k e ∘ₗ LinearMap.mulRight k cJ)
    (q ∘ₗ LinearMap.mulLeft k cI)
  have hh : ∀ u v, h u v = β (q (e * (u * cJ))) (q (cI * v)) := fun _ _ => rfl
  refine ⟨h, fun u b v => ?_, fun z hz u v => by
    rw [hh, ← mul_assoc cI v z, M.q_zero z hz, map_zero], fun U W hUW => ?_⟩
  · rw [← addStrandQuot_mk, hh, hh]
    set b' := cyclotomicMk P n a (cornerIdem P n O * b * cornerIdem P n O) with hb
    set A := addStrandQuot P n a b' with hA
    have hεA : addStrandQuot P n a (cyclotomicMk P n a (cornerIdem P n O)) * A = A := by
      rw [hA, ← map_mul, hb, ← map_mul, ← mul_assoc, ← mul_assoc, cornerIdem_mul_self]
    have hεc : ∀ c, c ∈ S → (cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O)) * (A *
        cyclotomicMk P (n + 1) a (colour P n c)) =
        A * cyclotomicMk P (n + 1) a (colour P n c) := fun c hc => by
      rw [hA, (commute_addStrandQuot_colour b' c).eq,
        ← addStrandQuot_cornerIdem_mul_colour hO hc, ← (commute_addStrandQuot_colour b' c).eq,
        ← mul_assoc, ← hA, hεA]
    have hAI : ∀ c, c ∈ S → A * cyclotomicMk P (n + 1) a (colour P n c) *
        (cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O)) =
        A * cyclotomicMk P (n + 1) a (colour P n c) := fun c hc => by
      rw [mul_assoc, ← colour_mul_addStrandQuot_cornerIdem hO hc,
        ← (commute_addStrandQuot_colour _ c).eq, ← mul_assoc, hA, ← map_mul, hb, ← map_mul,
        mul_assoc _ (cornerIdem P n O) (cornerIdem P n O), cornerIdem_mul_self]
    have h1 : q (e * (u * A * cJ)) = q (e * (u * cJ)) * T.shift i (p b') := by
      rw [← M.q_shift, ← hA, ← hcJ, ← M.q_mul, mul_assoc (e * (u * cJ)), hcJ, hεc _ (hι i),
        hA, (commute_addStrandQuot_colour b' (ι i)).eq]
      simp only [mul_assoc]
      rw [← mul_assoc (cyclotomicMk P (n + 1) a (colour P n (ι i))) (cyclotomicMk _ _ _ _),
        cyclotomicMk_colour_mul_self, ← (commute_addStrandQuot_colour b' (ι i)).eq]
    have h2 : T.shift j (p b') * q (cI * v) = q (cI * (A * v)) := by
      rw [← M.q_shift, ← hA, ← M.q_mul, hAI _ (hι j), hA,
        (commute_addStrandQuot_colour b' (ι j)).eq, ← hA, ← hcI]
      simp only [mul_assoc]
      rw [← mul_assoc A, hcI, (commute_addStrandQuot_colour b' (ι j)).eq, ← mul_assoc,
        ← mul_assoc, cyclotomicMk_colour_mul_self, mul_assoc]
    rw [h1, hβ.balanced, h2]
  · obtain ⟨U, rfl⟩ := cyclotomicMk_surjective U
    have hadd := hUW.above
    conv_lhs => rw [← hadd]
    rw [pullTensor_tmul, colourCorner_apply, hUW.right, hUW.colour_above, hadd, hh,
      map_mul (cyclotomicMk P (n + 1) a), map_mul (cyclotomicMk P (n + 1) a),
      map_mul (cyclotomicMk P (n + 1) a), hUW.colour_below, hUW.left, hUW.below, hcJ,
      hUW.colour_below, he, hUW.weight, hcI, hUW.colour_above]

/-- Two pairings of the block agree when they agree on the corner pairs. -/
lemma pairing_ext {β β' : B →ₗ[k] B →ₗ[k] V} (hβ : T.IsPairing i j x β)
    (hβ' : T.IsPairing i j x β')
    (h : ∀ U W, IsCornerPair O μ (ι j) (ι i) U W → β' (q U) (q W) = β (q U) (q W)) (b b' : B) :
    β' b b' = β b b' := by
  obtain ⟨u, v, huv⟩ := M.exists_eq (V := V) (i := i) (j := j) b b'
  have hp := h _ _ (isCornerPair_sandwich (O := O) (μ := μ) (c := ι j) (d := ι i) u v)
  have hf : ∀ c, c ∈ S → cyclotomicMk P (n + 1) a (colour P n c) *
      cyclotomicMk P (n + 1) a (addStrand P n (cornerIdem P n O)) =
        cyclotomicMk P (n + 1) a (colour P n c) *
            (cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O)) := fun c hc => by
    rw [← addStrandQuot_mk, colour_mul_addStrandQuot_cornerIdem hO hc]
  have hl : cyclotomicMk P (n + 1) a (addStrand P n (cornerIdem P n O)) *
      (cyclotomicMk P (n + 1) a (colour P n (ι j)) * v *
          (cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O))) =
        (cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O)) *
            (cyclotomicMk P (n + 1) a (colour P n (ι j)) * v *
            (cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O))) := by
    rw [← addStrandQuot_mk, mul_assoc _ v, addStrandQuot_cornerIdem_mul_colour hO (hι j)]
  rw [mul_assoc u, hf _ (hι i), hl, M.q_corner_left, M.q_corner_right, M.q_weightIdem_mul,
    M.q_corner_left, ← mul_assoc u, M.q_corner_right, ← M.q_weightIdem_mul, ← mul_assoc] at hp
  rw [huv β hβ, huv β' hβ', hp]

/-- For two colours the comparison of the tower is bijective at the block. -/
theorem commutes_of_ne (hij : ι i ≠ ι j) : T.Commutes i j x 0 := by
  intro V _ _ β hβ cf _
  obtain ⟨h, hbal, hZ, hpair⟩ := M.exists_pull hO hι hβ
  let R' := r ∘ₗ mixedMap P n a ∘ₗ cornerProj P n a O μ (ι j) (ι i)
  let g := pullTensor h hO (hι i) hbal (hι j) ∘ₗ cornerProj P n a O μ (ι j) (ι i)
  have hker : LinearMap.ker R' ≤ LinearMap.ker g := fun t ht =>
    pullTensor_eq_zero_of_ne h hO (hι i) hbal (hι j) hZ M.Z_comm μ hij.symm
      (mixedProj_cornerProj O μ _ _ t) (by
        have h0 := M.r_ker i _ (mixedMap_cornerProj_mul_colour μ (hι j) (hι i) hO t) ht
        rw [mixedMap_cornerProj hO μ (hι j) (hι i)] at h0 ⊢
        simp only [← mul_assoc, cyclotomicMk_cornerIdem_mul_self] at h0
        simpa only [mul_assoc, cyclotomicMk_cornerIdem_mul_self] using h0)
  obtain ⟨L, hL⟩ := exists_factor R' g hker
  have hLpair : ∀ U W, IsCornerPair O μ (ι j) (ι i) U W →
      L (T.shift j (q U) * T.cross j i * T.shift i (q W)) = β (q U) (q W) := fun U W hUW => by
    rw [← M.r_mixedMap_pair hO hι hUW, ← hpair U W hUW]
    simpa [R', g, hUW.cornerProj_eq] using LinearMap.congr_fun hL (mixedTmul P n a U W)
  let proj : B →ₗ[k] B :=
    LinearMap.mulRight k (T.e i) ∘ₗ LinearMap.mulLeft k (T.shift j (T.block x))
  have hproj : ∀ P', proj P' = T.shift j (T.block x) * P' * T.e i := fun _ => rfl
  refine ⟨(L ∘ₗ proj, fun m => m.elim0), ⟨fun P' => ?_, fun m => m.elim0, fun b b' => ?_,
    fun m => m.elim0⟩, fun ⟨f, d⟩ ⟨hf, _, hfd, _⟩ => Prod.ext ?_ (funext fun m => m.elim0)⟩
  · show L (proj _) = L (proj _)
    rw [hproj, hproj, M.proj_proj]
  · show L (proj _) + ∑ m : Fin _, _ = _
    rw [Finset.sum_eq_zero fun m _ => m.elim0, add_zero]
    let β' : B →ₗ[k] B →ₗ[k] V := LinearMap.mk₂ k
      (fun b b' => L (proj (T.shift j b * T.cross j i * T.shift i b')))
      (fun a b q => by simp only [map_add, add_mul])
      (fun c b q => by simp only [map_smul, smul_mul_assoc])
      (fun b p q => by simp only [map_add, mul_add])
      (fun c b q => by simp only [map_smul, mul_smul_comm])
    show β' b b' = β b b'
    refine M.pairing_ext hO hι hβ ⟨fun b q => ?_, fun b c q => ?_, fun b q => ?_⟩
      (fun U W hUW => ?_) b b'
    · show L (proj _) = L (proj _)
      rw [map_mul (T.shift j), mul_assoc _ _ (T.cross j i), Tower.e, T.shift_one_mul_cross]
    · show L (proj _) = L (proj _)
      rw [map_mul (T.shift j), mul_assoc _ _ (T.cross j i), ← T.cross_comm, map_mul (T.shift i)]
      simp only [mul_assoc]
    · show L (proj _) = L (proj _)
      rw [hproj, hproj, map_mul (T.shift j)]
      simp only [← mul_assoc]
      rw [← map_mul (T.shift j), M.block_mul_self]
    · show L (proj _) = _
      rw [hproj, M.proj_pair hUW, hLpair U W hUW]
  · ext P'
    show f P' = L (proj P')
    have hR : f ∘ₗ R' = g := LinearMap.ext fun t => by
      have ht := cornerProj_mem_span hO (μ := μ) (c := ι j) (hι i) t
      show f (r (mixedMap P n a _)) = pullTensor h hO (hι i) hbal (hι j) _
      generalize cornerProj P n a O μ (ι j) (ι i) t = w at ht ⊢
      induction ht using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨U, W, hUW, rfl⟩ := hw
        have hb := hfd (q U) (q W)
        rw [Finset.sum_eq_zero fun m _ => m.elim0, add_zero] at hb
        rw [M.r_mixedMap_pair hO hι hUW, hpair U W hUW, hb]
      | zero => simp
      | add y z _ _ hy hz => simp only [map_add, hy, hz]
      | smul c y _ hy => simp only [map_smul, hy]
    rw [← hf P', hproj]
    obtain ⟨W, hW⟩ := M.exists_sandwich_eq hO hι i j P'
    obtain ⟨t, ⟨ht, hmap⟩, -⟩ := existsUnique_mixedMap_eq μ hij.symm
      (Y := sandwichQuot P n a μ (ι j) (ι i) W) (by
        obtain ⟨y, rfl⟩ := cyclotomicMk_surjective W
        rw [sandwichQuot_mk, sandwichQuot_mk, sandwich_sandwich])
    have hRt : R' t = T.shift j (T.block x) * P' * T.e i := by
      show r _ = _
      rw [LinearMap.comp_apply, mixedMap_cornerProj hO μ (hι j) (hι i), M.r_corner,
          ← mixedMap_mixedProj, ht, hmap, hW]
    rw [← hRt, ← LinearMap.comp_apply f R', hR, ← hL, LinearMap.comp_apply]

/-- A pairing and forms on dots come from a form on diagrams and counits. -/
lemma exists_form (hmonic : (a (ι i)).Monic) {β : B →ₗ[k] B →ₗ[k] V}
    (hβ : T.IsPairing i i x β) (cf : Fin (loopDegree D a (ι i) μ.1).toNat → B →ₗ[k] V) :
    ∃ L : B × (Fin (-loopDegree D a (ι i) μ.1).toNat → B) →ₗ[k] V,
      (∀ U W, IsCornerPair O μ (ι i) (ι i) U W →
        L (T.shift i (q U) * T.cross i i * T.shift i (q W),
          fun l : Fin (-loopDegree D a (ι i) μ.1).toNat =>
            q U * (T.e i * T.dot i ^ (l : ℕ)) * q W) =
          β (q U) (q W)) ∧
      ∀ (m : Fin (loopDegree D a (ι i) μ.1).toNat) b,
        L (T.shift i (T.block x * b) * T.dot i ^ (m : ℕ), 0) = cf m (T.block x * b) := by
  obtain ⟨h, hbal, hZ, hpair⟩ := M.exists_pull hO hι hβ
  set ε := cyclotomicMk P (n + 1) a (cornerIdem P (n + 1) O) with hε
  set e := cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ) with he
  let cut : CyclotomicAlgebra P (n + 1) a →ₗ[k] CyclotomicAlgebra P (n + 1) a :=
    LinearMap.mulLeft k ε ∘ₗ LinearMap.mulRight k ε ∘ₗ LinearMap.mulRight k e
  have hcut : ∀ u, cut u = ε * (u * e) * ε := fun u => (mul_assoc ε (u * e) ε).symm
  let cp := cornerProj P n a O μ (ι i) (ι i)
  let R' := (r.prodMap (LinearMap.pi fun l : Fin (-loopDegree D a (ι i) μ.1).toNat =>
      q ∘ₗ LinearMap.proj l)) ∘ₗ relationMap P n a μ (ι i) ∘ₗ
    cp.prodMap (LinearMap.pi fun l : Fin (loopDegree D a (ι i) μ.1).toNat =>
      cut ∘ₗ LinearMap.proj l)
  let g := (pullTensor h hO (hι i) hbal (hι i) ∘ₗ cp).coprod
    (∑ l : Fin (loopDegree D a (ι i) μ.1).toNat, cf l ∘ₗ q ∘ₗ cut ∘ₗ LinearMap.proj l)
  have hR : ∀ t c, R' (t, c) = (r (mixedMap P n a (cp t)) +
      ∑ l, r (addStrandQuot P (n + 1) a (cut (c l)) *
        cyclotomicMk P (n + 2) a (SizeAlgebra.X P (n + 1) ^ (l : ℕ) * colour P (n + 1) (ι i))),
      fun l : Fin (-loopDegree D a (ι i) μ.1).toNat =>
        q (dottedCounit P n a (ι i) l (cp t))) := fun t c => by
    refine Prod.ext ?_ rfl
    show r (relationMap P n a μ (ι i) (cp t, fun l => cut (c l))).1 = _
    rw [relationMap_apply, map_add, map_sum]
  have hg : ∀ t c, g (t, c) =
      pullTensor h hO (hι i) hbal (hι i) (cp t) + ∑ l, cf l (q (cut (c l))) := fun t c => by
    simp [g]
  have hker : LinearMap.ker R' ≤ LinearMap.ker g := by
    rintro ⟨t, c⟩ htc
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (LinearMap.mem_ker.1 htc)
    have hmap : relationMap P n a μ (ι i) (cp t, fun l => cut (c l)) ∈
        (Submodule.span k {Y | ∃ W, ∃ z ∈ Z, Y = W * addStrandQuot P (n + 1) a z}).prod
          (Submodule.pi Set.univ fun _ => Submodule.span k {x | ∃ v, ∃ z ∈ Z, x = v * z}) := by
      refine ⟨?_, fun l _ => ?_⟩
      · have hfix : (cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O)) *
            (relationMap P n a μ (ι i) (cp t,
            fun l => cut (c l))).1 * (cyclotomicMk P (n + 2) a (cornerIdem P (n + 2) O)) =
            (relationMap P n a μ (ι i) (cp t, fun l => cut (c l))).1 := by
          simp only [relationMap_apply, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, cp]
          refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun l _ => ?_)
          · rw [mixedMap_cornerProj hO μ (hι i) (hι i)]
            simp only [← mul_assoc, cyclotomicMk_cornerIdem_mul_self]
            simp only [mul_assoc, cyclotomicMk_cornerIdem_mul_self]
          · rw [hcut, addStrandQuot_corner_mul_dots hO (hι i)]
            simp only [← mul_assoc, cyclotomicMk_cornerIdem_mul_self]
            simp only [mul_assoc, cyclotomicMk_cornerIdem_mul_self]
        rw [← hfix]
        refine M.r_ker i _ ?_ h1
        simp only [relationMap_apply, add_mul, Finset.sum_mul, mul_assoc, ← map_mul,
          colour_mul_self]
        rw [mixedMap_cornerProj_mul_colour μ (hι i) (hι i) hO t]
      · have hfix : ε * dottedCounit P n a (ι i) l (cp t) * ε =
            dottedCounit P n a (ι i) l (cp t) := by
          show ε * dottedCounit P n a (ι i) l (cornerProj P n a O μ (ι i) (ι i) t) * ε = _
          rw [dottedCounit_cornerProj, hε]
          simp only [← mul_assoc, cyclotomicMk_cornerIdem_mul_self]
          simp only [mul_assoc, cyclotomicMk_cornerIdem_mul_self]
        show dottedCounit P n a (ι i) l (cp t) ∈ _
        rw [← hfix]
        exact M.q_ker _ (congrFun h2 l)
    obtain ⟨ht, hc⟩ := pullTensor_eq_zero_of_relationMap_mem h hO (hι i) hbal hZ M.Z_comm hmonic μ
      (mixedProj_cornerProj O μ _ _ t) (c := fun l => cut (c l)) (fun l => by
        rw [hcut, mul_assoc (ε * _) ε e, ← (commute_cyclotomicMk_weightIdem μ ε).eq]
        simp only [mul_assoc, he]
        simp only [← mul_assoc]
        rw [mul_assoc _ (cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ))
          (cyclotomicMk P (n + 1) a (weightIdem P (n + 1) μ)),
          cyclotomicMk_weightIdem_mul_self]) hmap
    have hq : ∀ u ∈ Submodule.span k {x | ∃ v, ∃ z ∈ Z, x = v * z}, q u = 0 := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨v, z, hz, rfl⟩ := hu
        exact M.q_zero z hz v
      | zero => exact map_zero q
      | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
      | smul c y _ hy => rw [map_smul, hy, smul_zero]
    rw [LinearMap.mem_ker, hg, ht, zero_add]
    exact Finset.sum_eq_zero fun l _ => by rw [hq _ (hc l), map_zero]
  obtain ⟨L, hL⟩ := exists_factor R' g hker
  refine ⟨L, fun U W hUW => ?_, fun m b => ?_⟩
  · have hm := LinearMap.congr_fun hL (mixedTmul P n a U W, 0)
    rw [LinearMap.comp_apply, hR, hg, show cp (mixedTmul P n a U W) = _ from hUW.cornerProj_eq,
      M.r_mixedMap_pair hO hι hUW, hpair U W hUW] at hm
    simpa [M.q_dottedCounit_pair hO hι hUW] using hm
  · obtain ⟨u, hu, hub⟩ := M.exists_weight_eq b
    have hm := LinearMap.congr_fun hL (0, Pi.single m u)
    rw [LinearMap.comp_apply, hR, hg, Finset.sum_eq_single m
        (fun l _ hl => by simp [Pi.single_eq_of_ne hl]) (by simp), Finset.sum_eq_single m
        (fun l _ hl => by simp [Pi.single_eq_of_ne hl]) (by simp), Pi.single_eq_same,
      M.r_dots, hcut, M.q_corner, hu, hub] at hm
    simpa [Pi.zero_def] using hm

/-- Forms on diagrams and counits agree when they agree on the diagrams of corner pairs and of
dots. -/
lemma form_ext (hmonic : (a (ι i)).Monic)
    {L L' : B × (Fin (-loopDegree D a (ι i) μ.1).toNat → B) →ₗ[k] V}
    (h₁ : ∀ U W, IsCornerPair O μ (ι i) (ι i) U W →
      L (T.shift i (q U) * T.cross i i * T.shift i (q W),
          fun l : Fin (-loopDegree D a (ι i) μ.1).toNat =>
            q U * (T.e i * T.dot i ^ (l : ℕ)) * q W) =
        L' (T.shift i (q U) * T.cross i i * T.shift i (q W),
          fun l : Fin (-loopDegree D a (ι i) μ.1).toNat =>
            q U * (T.e i * T.dot i ^ (l : ℕ)) * q W))
    (h₂ : ∀ (m : Fin (loopDegree D a (ι i) μ.1).toNat) b,
      L (T.shift i (T.block x * b) * T.dot i ^ (m : ℕ), 0) =
        L' (T.shift i (T.block x * b) * T.dot i ^ (m : ℕ), 0))
    (P' : B) {v : Fin (-loopDegree D a (ι i) μ.1).toNat → B} (hv : ∀ l, T.block x * v l = v l) :
    L (T.shift i (T.block x) * P' * T.e i, v) = L' (T.shift i (T.block x) * P' * T.e i, v) := by
  obtain ⟨W, hW⟩ := M.exists_sandwich_eq hO hι i i P'
  choose u hu hub using fun l => M.exists_weight_eq (v l)
  obtain ⟨⟨t, c⟩, ⟨ht, hc, hmap, hcounit⟩, -⟩ := existsUnique_mixedMap_add_eq hmonic μ
    (Y := sandwichQuot P n a μ (ι i) (ι i) W) (by
      obtain ⟨y, rfl⟩ := cyclotomicMk_surjective W
      rw [sandwichQuot_mk, sandwichQuot_mk, sandwich_sandwich]) (v := u) hu
  let Φ : MixedTensor P n a →ₗ[k] B × (Fin (-loopDegree D a (ι i) μ.1).toNat → B) :=
    (r ∘ₗ mixedMap P n a).prod
      (LinearMap.pi fun l : Fin (-loopDegree D a (ι i) μ.1).toNat => q ∘ₗ dottedCounit P n a (ι i)
          l)
  have hx : (T.shift i (T.block x) * P' * T.e i, v) =
      Φ (cornerProj P n a O μ (ι i) (ι i) t) +
        ∑ m : Fin (loopDegree D a (ι i) μ.1).toNat,
          (T.shift i (T.block x * q (c m)) * T.dot i ^ (m : ℕ),
            (0 : Fin (-loopDegree D a (ι i) μ.1).toNat → B)) := by
    refine Prod.ext ?_ (funext fun l => ?_)
    · rw [← hW, ← hmap, map_add, map_sum, Prod.fst_add, Prod.fst_sum]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun m _ => ?_)
      · show _ = r (mixedMap P n a _)
        rw [mixedMap_cornerProj hO μ (hι i) (hι i), M.r_corner, ← mixedMap_mixedProj, ht]
      · rw [M.r_dots, ← M.q_mul_weight, hc]
    · rw [Prod.snd_add, Prod.snd_sum, Finset.sum_const_zero, add_zero]
      show v l = q (dottedCounit P n a (ι i) l _)
      rw [dottedCounit_cornerProj, M.q_corner, ht, hcounit, hub, hv]
  have hpairs : L (Φ (cornerProj P n a O μ (ι i) (ι i) t)) =
      L' (Φ (cornerProj P n a O μ (ι i) (ι i) t)) := by
    have hs := cornerProj_mem_span hO (μ := μ) (c := ι i) (hι i) t
    generalize cornerProj P n a O μ (ι i) (ι i) t = w at hs ⊢
    induction hs using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨U, W', hUW, rfl⟩ := hw
      have hΦ : Φ (mixedTmul P n a U W') = (T.shift i (q U) * T.cross i i * T.shift i (q W'),
          fun l : Fin (-loopDegree D a (ι i) μ.1).toNat =>
            q U * (T.e i * T.dot i ^ (l : ℕ)) * q W') :=
        Prod.ext (M.r_mixedMap_pair hO hι hUW)
          (funext fun l => M.q_dottedCounit_pair hO hι hUW l)
      rw [hΦ, h₁ U W' hUW]
    | zero => simp only [map_zero]
    | add y z _ _ hy hz => simp only [map_add, hy, hz]
    | smul c y _ hy => simp only [map_smul, hy]
  rw [hx, map_add, map_add, map_sum, map_sum, hpairs]
  exact congrArg _ (Finset.sum_congr rfl fun m _ => h₂ m _)

/-- For one colour the comparison of the tower, of the index of the loop, is bijective at the
block. -/
theorem commutes_self (hmonic : (a (ι i)).Monic) :
    T.Commutes i i x (loopDegree D a (ι i) μ.1) := by
  intro V _ _ β hβ cf hcf
  obtain ⟨L, hLpair, hLdot⟩ := M.exists_form hO hι hmonic hβ cf
  let f : B →ₗ[k] V := L ∘ₗ LinearMap.inl k _ _ ∘ₗ LinearMap.mulRight k (T.e i) ∘ₗ
    LinearMap.mulLeft k (T.shift i (T.block x))
  let d : Fin (-loopDegree D a (ι i) μ.1).toNat → B →ₗ[k] V := fun l =>
    L ∘ₗ LinearMap.inr k _ _ ∘ₗ LinearMap.single k (fun _ => B) l ∘ₗ
      LinearMap.mulLeft k (T.block x)
  have hf : ∀ P', f P' = L (T.shift i (T.block x) * P' * T.e i, 0) := fun _ => rfl
  have hd : ∀ l b, d l b = L (0, Pi.single l (T.block x * b)) := fun _ _ => rfl
  have hdot : ∀ b (m : ℕ), T.shift i (T.block x) * (T.shift i b * T.dot i ^ m) * T.e i =
      T.shift i (T.block x * b) * T.dot i ^ m := fun b m => by
    simp only [← mul_assoc]
    rw [← map_mul, mul_assoc _ _ (T.e i), ← (T.e_mul_dot_pow i _).eq, ← mul_assoc, T.shift_mul_e]
  refine ⟨(f, d), ⟨fun P' => ?_, fun m b => ?_, fun b b' => ?_, fun m b => ?_⟩,
    fun ⟨f', d'⟩ ⟨hf', hd', hfd', hfc'⟩ => ?_⟩
  · show f _ = f _
    rw [hf, hf, M.proj_proj]
  · rw [hd, hd, ← mul_assoc, M.block_mul_self]
  · let β' : B →ₗ[k] B →ₗ[k] V := LinearMap.mk₂ k
      (fun b b' => f (T.shift i b * T.cross i i * T.shift i b') +
        ∑ m, d m (b * (T.e i * T.dot i ^ (m : ℕ)) * b'))
      (fun a b q => by
        simp only [map_add, add_mul, Finset.sum_add_distrib]
        exact add_add_add_comm _ _ _ _)
      (fun c b q => by simp only [map_smul, smul_mul_assoc, Finset.smul_sum, smul_add])
      (fun b p q => by
        simp only [map_add, mul_add, Finset.sum_add_distrib]
        exact add_add_add_comm _ _ _ _)
      (fun c b q => by simp only [map_smul, mul_smul_comm, Finset.smul_sum, smul_add])
    show β' b b' = β b b'
    refine M.pairing_ext hO hι hβ ⟨fun b q => ?_, fun b c q => ?_, fun b q => ?_⟩
      (fun U W hUW => ?_) b b'
    · show f _ + _ = f _ + _
      rw [map_mul (T.shift i), mul_assoc _ _ (T.cross i i), Tower.e, T.shift_one_mul_cross]
      simp only [mul_assoc]
      simp only [← mul_assoc (T.shift i 1) (T.shift i 1), ← map_mul, one_mul]
    · show f _ + _ = f _ + _
      rw [map_mul (T.shift i), mul_assoc _ _ (T.cross i i), ← T.cross_comm,
        map_mul (T.shift i) (T.shift i c)]
      simp only [mul_assoc]
      refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
      congr 2
      rw [← mul_assoc (T.shift i c), T.shift_mul_e, ← mul_assoc (T.dot i ^ _),
        T.dot_pow_comm, ← mul_assoc (T.e i), ← mul_assoc (T.e i), T.e_mul_shift, mul_assoc]
    · show f _ + _ = f _ + _
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun m _ => ?_)
      · rw [hf, hf, map_mul (T.shift i)]
        simp only [← mul_assoc]
        rw [← map_mul, M.block_mul_self]
      · rw [hd, hd]
        simp only [← mul_assoc, M.block_mul_self]
    · show f _ + ∑ m, d m _ = _
      simp only [hf, hd, M.proj_pair hUW, ← hLpair U W hUW]
      rw [← map_sum, ← map_add]
      refine congrArg L (Prod.ext (by simp [Prod.fst_sum]) ?_)
      rw [Prod.snd_add, Prod.snd_sum, zero_add]
      simp only [← mul_assoc, ← M.q_weightIdem_mul, hUW.weight]
      exact Finset.univ_sum_single _
  · rw [hf, hdot, hLdot, hcf]
  · let L' : B × (Fin (-loopDegree D a (ι i) μ.1).toNat → B) →ₗ[k] V :=
      f'.coprod (∑ l, d' l ∘ₗ LinearMap.proj l)
    have hL' : ∀ y v, L' (y, v) = f' y + ∑ l, d' l (v l) := fun y v => by simp [L']
    have hext : ∀ P' v, (∀ l, T.block x * v l = v l) →
        L' (T.shift i (T.block x) * P' * T.e i, v) = L (T.shift i (T.block x) * P' * T.e i, v) :=
      fun P' v hv => M.form_ext hO hι hmonic
        (fun U W hUW => by rw [hL', hLpair U W hUW]; exact hfd' (q U) (q W))
        (fun m b => by
          rw [hL', hLdot, ← hfc']
          simp) P' hv
    refine Prod.ext (LinearMap.ext fun P' => ?_) (funext fun m => LinearMap.ext fun b => ?_)
    · have he := hext P' 0 fun l => mul_zero _
      rw [hL', hf'] at he
      simpa [hf] using he
    · have he := hext 0 (Pi.single m (T.block x * b)) fun l => by
        rcases eq_or_ne l m with rfl | hl
        · rw [Pi.single_eq_same, ← mul_assoc, M.block_mul_self]
        · rw [Pi.single_eq_of_ne hl, mul_zero]
      rw [mul_zero, zero_mul, hL', map_zero, zero_add, Finset.sum_eq_single m
        (fun l _ hl => by simp [Pi.single_eq_of_ne hl]) (by simp), Pi.single_eq_same, hd'] at he
      rw [hd]
      exact he

end IsCornerModel

end Canon.KLR.SizeAlgebra

end
