/-
Coordinates of a line in the orbit of a highest weight vector, and of the points that keep it.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ClosedTranslates
import Canon.Lemmas.StatementNotions.GenusOne.HighestColumn
import Canon.Lemmas.StatementNotions.GenusOne.ParabolicPoints

/-!
# Coordinates of a line and of the points that keep it

Lemmas only.  Let `g` be a point over a field `L`, and let the ratios of the coordinates of the
image of a highest weight vector lie in a ring `T`.  Up to a constant point and a point of the
parabolic subgroup, `g` is a product of lower root points with coordinates in `T`.  If `T` is local,
a point over `T` that keeps the line of the vector is a constant point times a point of the big cell
of the parabolic subgroup.

## Main results

* `HopfAlgebra.CellDatum.exists_line_coordinates`: coordinates of the line.
* `HopfAlgebra.CellDatum.exists_parabolic_coordinates`: coordinates of a point that keeps the line.
* `HopfAlgebra.CellDatum.exists_constant_mem_lineStabilizer`: the constant point.
* `HopfAlgebra.CellDatum.exists_eq_conj`: coordinates of a point together with a line that it keeps.
-/

noncomputable section

open Multiplicative (ofAdd)
open RootPairing

universe u

namespace HopfAlgebra

/-- Constant translates of a general point are general. -/
theorem injective_constant_mul {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    {L : Type u} [CommRing L] [Algebra k L] (γ : Points k H k) {g : Points k H L}
    (hg : Function.Injective g.toAlgHom) :
    Function.Injective (pointsMap k H (Algebra.ofId k L) γ * g).toAlgHom := by
  let x : Points k H H := Points.ofAlgHom k H (AlgHom.id k H)
  have hx {S : Type u} [CommRing S] [Algebra k S] (g : Points k H S) :
      pointsMap k H g.toAlgHom x = g := Points.toAlgHom_injective (AlgHom.ext fun _ => rfl)
  have hγ {S : Type u} [CommRing S] [Algebra k S] (φ : H →ₐ[k] S) (γ : Points k H k) :
      pointsMap k H φ (pointsMap k H (Algebra.ofId k H) γ) = pointsMap k H (Algebra.ofId k S) γ :=
    Points.toAlgHom_injective (AlgHom.ext fun _ => φ.commutes _)
  have h1 : (pointsMap k H (Algebra.ofId k L) γ * g).toAlgHom =
      g.toAlgHom.comp (pointsMap k H (Algebra.ofId k H) γ * x).toAlgHom := by
    rw [← Points.toAlgHom_pointsMap, map_mul, hx, hγ]
  rw [h1]
  refine hg.comp ?_
  let y : Points k H H := pointsMap k H (Algebra.ofId k H) γ⁻¹ * x
  have h2 : y.toAlgHom.comp (pointsMap k H (Algebra.ofId k H) γ * x).toAlgHom = AlgHom.id k H := by
    rw [← Points.toAlgHom_pointsMap, map_mul, hx, hγ, ← mul_assoc, ← map_mul, mul_inv_cancel,
      map_one, one_mul]
    rfl
  exact Function.LeftInverse.injective (g := y.toAlgHom) fun a => AlgHom.congr_fun h2 a

/-- A point over a local ring lies in the big cell if it does at the closed point. -/
theorem CellDatum.exists_cellPt_eq_of_residue {k : Type u} [Field k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)
    {T K : Type u} [CommRing T] [Algebra k T] [CommRing K] [Algebra k K] (ρ : T →ₐ[k] K)
    [IsLocalHom ρ] {g : Points k H T} {t : Multiplicative X →* K} {a : ι → K}
    (h : D.cellPt t a = pointsMap k H ρ g) : ∃ t a, D.cellPt t a = g := by
  obtain ⟨hinj, f, hf, hsurj⟩ := D.cell
  refine exists_cellPoint_eq hinj hf hsurj g ?_
  refine isUnit_of_map_unit ρ _ ?_
  rw [← AlgHom.comp_apply, ← Points.toAlgHom_pointsMap, ← h, cellPt, toAlgHom_cellPoint]
  exact hf.map (cellEval (k := k) t a)

namespace CellDatum

variable {k H ι X Y : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [AddCommGroup Y] {D : CellDatum k H ι X Y}
  {F : RootDecomposition D.torus D.P} (hF : D.root = F.rootCurve) {b : D.P.Base}
  {n : ℕ} {V : WeightRep D.torus n} {q : Fin n}

include hF in
/-- Lower root points do not change the leading coordinate of a highest weight vector. -/
theorem mat_rootProd_self (r : X →+ ℤ) {l : List ι} (hr : ∀ i ∈ l, 0 < r (D.P.root i)) {A : Type*}
    [CommRing A] [Algebra k A] (a : ι → A) (p : Fin n) : V.mat (D.rootProd l a) p p = 1 := by
  have h := (F.hasLeadingTerm_mat_prod V r (⊤ : Subalgebra k A) one_pos a l hr
    fun _ _ _ => trivial).1 p p le_rfl
  rw [if_pos rfl, ← hF] at h
  exact h

variable (hq : ∀ i, b.IsPos i → ∀ p, F.rootMat V i p q = 0)

include hF hq

/-- The coordinates of a product of lower root points are polynomials in the coordinates of the
image of a highest weight vector that none of the roots is orthogonal to. -/
theorem exists_rootProd_coordinates (r : X →+ ℤ) {l : List ι} (hr : ∀ i ∈ l, 0 < r (D.P.root i))
    (hnd : l.Nodup) (hl : ∀ i ∈ l, ¬ b.IsPos i ∧ D.P.coroot' i (V.χ q) ≠ 0) :
    ∃ G : ι → MvPolynomial (Fin n) k, ∀ {A : Type u} [CommRing A] [Algebra k A] (a : ι → A),
      ∀ i ∈ l, a i = MvPolynomial.aeval (fun p => V.mat (D.rootProd l a) p q) (G i) := by
  obtain ⟨G, hG⟩ := F.exists_column_polynomial V r l hnd hr (q := q) fun i hi =>
    F.exists_rootMat_ne_zero V (fun p => hq _ ((Base.IsPos.neg_iff_not b i).2 (hl i hi).1) p)
      (hl i hi).2
  refine ⟨G, fun {A _ _} a i hi => ?_⟩
  have h := hG a i hi
  rw [← hF] at h
  exact h

variable (hb : ∀ i, i ∈ D.lpos ↔ b.IsPos i) (r : X →+ ℤ)
  (hr : ∀ i, ¬ b.IsPos i → 0 < r (D.P.root i)) {l₁ l₂ : List ι} (hl : D.lneg = l₁ ++ l₂)
  (h₁ : ∀ i ∈ l₁, D.P.coroot' i (V.χ q) ≠ 0) (h₂ : ∀ i ∈ l₂, D.P.coroot' i (V.χ q) = 0)

include hb hr hl h₁ h₂

/-- **Coordinates of a line.** Let `g` carry a highest weight vector to a multiple of `ξ`, with
coordinates in `T`.  If a constant translate of `ξ` has a unit as leading coordinate, `g` is the
product of a constant point, lower root points with coordinates in `T` and a point of the parabolic
subgroup. -/
theorem exists_line_coordinates {L T : Type u} [Field L] [Algebra k L] [CommRing T] [Algebra k T]
    (j : T →ₐ[k] L) {g y : Points k H L} (hy : y ∈ D.borel b L)
    (hgy : Function.Injective (g * y).toAlgHom) {ξ : Fin n → T} {s : L}
    (hξ : ∀ p, j (ξ p) = s * V.mat g p q) {γ : Points k H k}
    (hγ : IsUnit (∑ p, algebraMap k T (γ⁻¹.toAlgHom (V.c q p)) * ξ p)) :
    ∃ (a : ι → T) (p : Points k H L),
      pointsMap k H j (pointsMap k H (Algebra.ofId k T) γ * D.rootProd l₁ a) * p = g ∧
      ∀ μ, (∀ i, D.P.coroot' i (V.χ q) = 0 → D.P.coroot' i μ = 0) → p ∈ D.parabolic b μ L := by
  let cT := pointsMap k H (Algebra.ofId k T)
  let cL := pointsMap k H (Algebra.ofId k L)
  have hcj (γ : Points k H k) : pointsMap k H j (cT γ) = cL γ := by
    rw [pointsMap_pointsMap]
    exact congrArg (fun φ => pointsMap k H φ γ) (Subsingleton.elim _ _)
  have hlneg {i : ι} (hi : i ∈ l₁) : ¬ b.IsPos i := fun h =>
    (D.mem_lneg_iff i).1 (hl ▸ List.mem_append_left _ hi) ((hb i).2 h)
  obtain ⟨G, hG⟩ := exists_rootProd_coordinates hF hq r (fun i hi => hr i (hlneg hi))
    (D.lneg_nodup.sublist (hl ▸ List.sublist_append_left l₁ l₂)) fun i hi => ⟨hlneg hi, h₁ i hi⟩
  obtain ⟨f, hf, hfc⟩ := D.exists_cellFunction
  -- the translate of the flag in the big cell
  obtain ⟨t', a', hta⟩ := hfc (cL γ⁻¹ * (g * y)) (IsUnit.mk0 _ fun h => hf (by
    rw [(map_eq_zero_iff _ (injective_constant_mul γ⁻¹ hgy)).1 h, map_zero]))
  let p' := D.rootProd l₂ a' * D.borelPt t' a' * y⁻¹
  have hp' : cL γ⁻¹ * g = D.rootProd l₁ a' * p' := by
    rw [← D.lowerPt_mul_borelPt, lowerPt, hl, List.map_append, List.prod_append,
      ← mul_assoc (cL γ⁻¹), ← mul_inv_eq_iff_eq_mul] at hta
    rw [← hta]
    simp only [p', mul_assoc]
    rfl
  have hpμ {μ : X} (hμ : ∀ i, D.P.coroot' i (V.χ q) = 0 → D.P.coroot' i μ = 0) :
      p' ∈ D.parabolic b μ L :=
    mul_mem (mul_mem (rootProd_mem_parabolic (fun i hi => .inr (hμ i (h₂ i hi))) a')
      (D.borel_le_parabolic b μ L (borelPt_mem_borel (fun i hi => (hb i).1 hi) t' a')))
      (inv_mem (D.borel_le_parabolic b μ L hy))
  have hpq : p' ∈ V.lineStabilizer q L :=
    parabolic_le_lineStabilizer hF hq L (hpμ fun _ h => h)
  -- its coordinates lie in the local ring
  have hz (p : Fin n) : j (∑ r, algebraMap k T (γ⁻¹.toAlgHom (V.c p r)) * ξ r) =
      s * (V.mat (D.rootProd l₁ a') p q * V.mat p' q q) := by
    rw [← V.mat_mul_of_mem_lineStabilizer _ hpq, ← hp', V.mat_mul, Matrix.mul_apply, Finset.mul_sum,
      map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, j.commutes, hξ, mul_left_comm]
    rfl
  obtain ⟨z, hz'⟩ := hγ
  let η (p : Fin n) : T := (∑ r, algebraMap k T (γ⁻¹.toAlgHom (V.c p r)) * ξ r) * ↑z⁻¹
  have hη (p : Fin n) : j (η p) = V.mat (D.rootProd l₁ a') p q := by
    have h1 := hz q
    rw [← hz', mat_rootProd_self hF r fun i hi => hr i (hlneg hi), one_mul] at h1
    have h2 : j ↑z * j ↑z⁻¹ = 1 := by rw [← map_mul, z.mul_inv, map_one]
    rw [map_mul, hz, mul_left_comm, mul_assoc, ← h1, h2, mul_one]
  refine ⟨fun i => MvPolynomial.aeval η (G i), p', ?_, fun μ hμ => hpμ hμ⟩
  have ha : pointsMap k H j (D.rootProd l₁ fun i => MvPolynomial.aeval η (G i)) =
      D.rootProd l₁ a' := by
    rw [map_rootProd]
    refine D.rootProd_congr fun i hi => ?_
    rw [hG a' i hi, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    exact congrArg (fun x => MvPolynomial.aeval x (G i)) (funext hη)
  rw [map_mul, hcj, ha, mul_assoc, ← hp', ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

/-- **Coordinates of a point that keeps the line** of a highest weight vector.  If the translate by
the constant point `δ⁻¹` lies in the big cell at the closed point, it lies in the big cell of the
parabolic subgroup. -/
theorem exists_parabolic_coordinates {T K : Type u} [CommRing T] [Algebra k T] [CommRing K]
    [Algebra k K] (ρ : T →ₐ[k] K) [IsLocalHom ρ] {p : Points k H T}
    (hp : p ∈ V.lineStabilizer q T) {δ : Points k H k} (hδ : δ ∈ V.lineStabilizer q k)
    {t₀ : Multiplicative X →* K} {a₀ : ι → K}
    (h : D.cellPt t₀ a₀ = pointsMap k H ρ ((pointsMap k H (Algebra.ofId k T) δ)⁻¹ * p)) :
    ∃ (t : Multiplicative X →* T) (a : ι → T), (∀ i ∈ l₁, a i = 0) ∧
      p = pointsMap k H (Algebra.ofId k T) δ * (D.rootProd l₂ a * D.borelPt t a) := by
  let cT := pointsMap k H (Algebra.ofId k T)
  have hlneg {i : ι} (hi : i ∈ l₁) : ¬ b.IsPos i := fun h =>
    (D.mem_lneg_iff i).1 (hl ▸ List.mem_append_left _ hi) ((hb i).2 h)
  obtain ⟨G, hG⟩ := exists_rootProd_coordinates hF hq r (fun i hi => hr i (hlneg hi))
    (D.lneg_nodup.sublist (hl ▸ List.sublist_append_left l₁ l₂)) fun i hi => ⟨hlneg hi, h₁ i hi⟩
  obtain ⟨t, a, hta⟩ := D.exists_cellPt_eq_of_residue ρ h
  have hone : D.rootProd l₁ (0 : ι → T) = 1 :=
    List.prod_eq_one fun g hg => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
      exact D.x_zero i
  rw [← D.lowerPt_mul_borelPt, lowerPt, hl, List.map_append, List.prod_append, mul_assoc] at hta
  change D.rootProd l₁ a * (D.rootProd l₂ a * D.borelPt t a) = _ at hta
  have hδT : cT δ ∈ V.lineStabilizer q T := fun i hi => by
    have h := congrArg (algebraMap k T) (hδ i hi)
    rw [map_zero] at h
    exact h
  have haq : D.rootProd l₁ a ∈ V.lineStabilizer q T := by
    rw [eq_mul_inv_of_mul_eq hta]
    exact mul_mem (mul_mem (inv_mem hδT) hp) (inv_mem (parabolic_le_lineStabilizer hF hq T
      (mul_mem (rootProd_mem_parabolic (fun i hi => .inr (h₂ i hi)) a)
        (D.borel_le_parabolic b _ T (borelPt_mem_borel (fun i hi => (hb i).1 hi) t a)))))
  have ha (i : ι) (hi : i ∈ l₁) : a i = 0 := by
    rw [hG a i hi, show (0 : T) = (0 : ι → T) i from rfl, hG 0 i hi, hone]
    refine congrArg (fun x => MvPolynomial.aeval x (G i)) (funext fun i => ?_)
    rw [V.mat_one, Matrix.one_apply]
    split_ifs with hi
    · rw [hi, mat_rootProd_self hF r fun i hi => hr i (hlneg hi)]
    · exact haq i hi
  refine ⟨t, a, ha, ?_⟩
  rw [← inv_mul_eq_iff_eq_mul, ← hta]
  exact mul_eq_right.2 ((D.rootProd_congr ha).trans hone)

omit [CharZero k] [Module.Free ℤ X] hF hq hb hr hl h₁ h₂ in
/-- Some translate of a point that keeps a line, by a constant point that keeps it, lies in the big
cell. -/
theorem exists_constant_mem_lineStabilizer [IsAlgClosed k] [Algebra.FiniteType k H] {K : Type u}
    [Field K] [Algebra k K] {p : Points k H K} (hp : p ∈ V.lineStabilizer q K) :
    ∃ δ ∈ V.lineStabilizer q k,
      ∃ t a, D.cellPt t a = (pointsMap k H (Algebra.ofId k K) δ)⁻¹ * p := by
  let I : Ideal H := Ideal.span {f | ∃ i ≠ q, V.c i q = f}
  have hI : I ≤ RingHom.ker p.toAlgHom := by
    rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact hp i hi
  obtain ⟨f, hf, hfc⟩ := D.exists_cellFunction
  obtain ⟨δ, hδ, hδf⟩ := exists_inv_mul_apply_ne_zero (I := I) (fun a ha => hI ha) hf
  exact ⟨δ, fun i hi => hδ (V.c i q) (Ideal.subset_span ⟨i, hi, rfl⟩), hfc _ (IsUnit.mk0 _ hδf)⟩

/-- **Coordinates at a point of a chart.** Let the general point of the group be `g y g⁻¹` with `y`
in the Borel subgroup, over a field that contains a local ring `T`.  If the point and the line of
`g` are defined over `T`, they have coordinates of the big cell over `T`, up to constant points. -/
theorem exists_eq_conj [IsAlgClosed k] [Algebra.FiniteType k H] {L T : Type u} [Field L]
    [Algebra k L] [CommRing T] [IsLocalRing T] [Algebra k T] (j : T →ₐ[k] L)
    (hj : Function.Injective j) {g y : Points k H L} (hy : y ∈ D.borel b L)
    (hgy : Function.Injective (g * y).toAlgHom) {pt : Points k H T}
    (hpt : pointsMap k H j pt = g * y * g⁻¹) {ξ : Fin n → T} {s : L}
    (hξ : ∀ p, j (ξ p) = s * V.mat g p q) {γ : Points k H k}
    (hγ : IsUnit (∑ p, algebraMap k T (γ⁻¹.toAlgHom (V.c q p)) * ξ p)) :
    ∃ (δ : Points k H k) (t : Multiplicative X →* T) (a : ι → T),
      pt = pointsMap k H (Algebra.ofId k T) γ * D.rootProd l₁ a *
        (pointsMap k H (Algebra.ofId k T) δ * (D.rootProd l₂ a * D.borelPt t a)) *
        (pointsMap k H (Algebra.ofId k T) γ * D.rootProd l₁ a)⁻¹ ∧
      (∃ c : L, c ≠ 0 ∧ ∀ p, V.mat g p q =
        j (V.mat (pointsMap k H (Algebra.ofId k T) γ * D.rootProd l₁ a) p q) * c) ∧
      ∀ {d : H} {μ : X}, Coalgebra.counit (R := k) d = 1 →
        (∀ {A : Type u} [CommRing A] [Algebra k A] (g : Points k H A),
          (∀ t, (g * D.tor t).toAlgHom d = g.toAlgHom d * t (ofAdd μ)) ∧
          ∀ i c, b.IsPos i ∨ D.P.coroot' i μ = 0 → (g * D.x i c).toAlgHom d = g.toAlgHom d) →
        (∀ i, D.P.coroot' i (V.χ q) = 0 → D.P.coroot' i μ = 0) →
          y.toAlgHom d = algebraMap k L (δ.toAlgHom d) * j (t (ofAdd μ)) := by
  classical
  let cT := pointsMap k H (Algebra.ofId k T)
  obtain ⟨a₁, p', hg, hp'⟩ := exists_line_coordinates hF hq hb r hr hl h₁ h₂ j hy hgy hξ hγ
  have hl₁ {i : ι} (hi : i ∈ l₁) : i ∈ D.lneg := hl ▸ List.mem_append_left _ hi
  have hpq : p' ∈ V.lineStabilizer q L := parabolic_le_lineStabilizer hF hq L (hp' _ fun _ h => h)
  -- the point moved to the parabolic subgroup
  let g₁ := cT γ * D.rootProd l₁ a₁
  change pointsMap k H j g₁ * p' = g at hg
  let p₂ := g₁⁻¹ * pt * g₁
  have hp₂ : pointsMap k H j p₂ = p' * y * p'⁻¹ := by
    rw [map_mul, map_mul, map_inv, hpt, ← hg]
    group
  have hp₂μ {μ : X} (hμ : ∀ i, D.P.coroot' i (V.χ q) = 0 → D.P.coroot' i μ = 0) :
      pointsMap k H j p₂ ∈ D.parabolic b μ L :=
    hp₂ ▸ mul_mem (mul_mem (hp' μ hμ) (D.borel_le_parabolic b μ L hy)) (inv_mem (hp' μ hμ))
  have hp₂q : p₂ ∈ V.lineStabilizer q T := fun p hp => hj (by
    rw [map_zero]
    exact parabolic_le_lineStabilizer hF hq L (hp₂μ fun _ h => h) p hp)
  let ρ : T →ₐ[k] IsLocalRing.ResidueField T := IsScalarTower.toAlgHom k T _
  have : IsLocalHom ρ := ⟨fun a ha => (IsLocalRing.residue_ne_zero_iff_isUnit a).1 ha.ne_zero⟩
  obtain ⟨δ, hδ, t₀, a₀, h₀⟩ := exists_constant_mem_lineStabilizer (D := D) (V := V) (q := q)
    (p := pointsMap k H ρ p₂) fun p hp => by
      have h := congrArg ρ (hp₂q p hp)
      rw [map_zero] at h
      exact h
  have h₀' : pointsMap k H ρ ((cT δ)⁻¹ * p₂) =
      (pointsMap k H (Algebra.ofId k _) δ)⁻¹ * pointsMap k H ρ p₂ := by
    rw [map_mul, map_inv, pointsMap_pointsMap]
    exact congrArg (fun φ => (pointsMap k H φ δ)⁻¹ * _) (Subsingleton.elim _ _)
  obtain ⟨t, a₂, -, h₃⟩ := exists_parabolic_coordinates hF hq hb r hr hl h₁ h₂ ρ hp₂q hδ
    (h₀.trans h₀'.symm)
  -- all coordinates together
  let a (i : ι) : T := if i ∈ l₁ then a₁ i else a₂ i
  have ha₁ : D.rootProd l₁ a = D.rootProd l₁ a₁ := D.rootProd_congr fun i hi => if_pos hi
  have hp₂a : p₂ = cT δ * (D.rootProd l₂ a * D.borelPt t a) := by
    have h1 : D.rootProd l₂ a = D.rootProd l₂ a₂ := D.rootProd_congr fun i hi => if_neg fun h =>
      List.disjoint_of_nodup_append (hl ▸ D.lneg_nodup) h hi
    have h2 : D.rootProd D.lpos a = D.rootProd D.lpos a₂ := D.rootProd_congr fun i hi =>
      if_neg fun h => (D.mem_lneg_iff i).1 (hl₁ h) hi
    refine h₃.trans (congrArg (cT δ * ·) ?_)
    exact congrArg₂ (· * ·) h1.symm (congrArg (D.tor t * ·) h2.symm)
  refine ⟨δ, t, a, ?_, ⟨V.mat p' q q, fun h => ?_, fun p => ?_⟩, fun {d μ} hd1 hd2 hμ => ?_⟩
  · change pt = cT γ * D.rootProd l₁ a * (cT δ * _) * (cT γ * D.rootProd l₁ a)⁻¹
    rw [← hp₂a, ha₁]
    simp only [p₂, g₁]
    group
  · have h1 := V.mat_mul_of_mem_lineStabilizer p'⁻¹ hpq q
    rw [inv_mul_cancel, V.mat_one, Matrix.one_apply_eq, h, mul_zero] at h1
    exact one_ne_zero h1
  · rw [ha₁, ← hg]
    exact V.mat_mul_of_mem_lineStabilizer _ hpq p
  · have hd : D.IsParabolicCharacter b μ d := ⟨hd1, hd2⟩
    have h2 : p₂.toAlgHom d = algebraMap k T (δ.toAlgHom d) * t (ofAdd μ) := by
      rw [hp₂a, show cT δ * (D.rootProd l₂ a * D.borelPt t a) =
        cT δ * D.rootProd l₂ a * D.tor t * D.rootProd D.lpos a by simp only [mul_assoc]; rfl,
        hd.apply_mul_rootProd _ fun i hi => .inl ((hb i).1 hi), (hd.2 _).1,
        hd.apply_mul_rootProd _ fun i hi => .inr (hμ i (h₂ i hi))]
      rfl
    rw [← hd.apply_conj (hp' μ hμ) (D.borel_le_parabolic b μ L hy), ← hp₂,
      Points.toAlgHom_pointsMap, AlgHom.comp_apply, h2, map_mul, j.commutes]

end CellDatum

end HopfAlgebra

end
