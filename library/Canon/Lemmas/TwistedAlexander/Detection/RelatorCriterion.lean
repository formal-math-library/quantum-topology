/-
The product criterion for rows known up to multiples of one relation.
-/
import Canon.Lemmas.TwistedAlexander.Detection.RelatorFiniteness
import Canon.Lemmas.TwistedAlexander.Detection.RelatorStage

/-!
# The product criterion up to a relation

In the product criterion let the rows `P` be solvable only up to left multiples of a relation `R`
among the `y - 1`.  If on every coset of the domain of the height some `1 - τ` lies in the right
ideal of the entries of `R`, for `τ` of height zero and infinite order, the two expansions of the
coefficients of `x k - 1` differ by a multiple of `R` with finitely many values in every slab;
moving it over leaves finitely supported coefficients.

* `TwistedAlexanderB.Detection.mem_closure_of_relator`
-/

noncomputable section

open MonoidAlgebra Matrix

namespace TwistedAlexanderB.Detection

variable {G : Type} [Group G] {l m n : Type*}

/-- Functions bounded below in height stay so under convolution. -/
theorem exists_le_of_vecConv [Fintype m] [Fintype n] {φ : G → ℝ}
    (hshift : ∀ h, ∃ C, ∀ g, |φ (g * h) - φ g| ≤ C) {c : m → G → ℚ} {L : ℝ}
    (hL : ∀ r g, c r g ≠ 0 → L ≤ φ g) (M : Matrix m n (MonoidAlgebra ℚ G)) :
    ∃ L' : ℝ, ∀ j g, vecConv c M j g ≠ 0 → L' ≤ φ g := by
  classical
  choose C hC using hshift
  refine ⟨L - ∑ r, ∑ j, ∑ h ∈ (M r j).coeff.support, |C h|, fun j g hg => ?_⟩
  rw [vecConv, Finset.sum_apply] at hg
  obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  obtain ⟨h, hh, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
  have h1 := hL r (g * h⁻¹) (left_ne_zero_of_mul hne)
  have h2 := hC h (g * h⁻¹)
  rw [inv_mul_cancel_right] at h2
  have h3 := (abs_le.1 h2).1
  have h4 := Finset.single_le_sum (f := fun h => |C h|) (fun _ _ => abs_nonneg _) hh
  have h5 := Finset.single_le_sum (f := fun j => ∑ h ∈ (M r j).coeff.support, |C h|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have h6 := Finset.single_le_sum (f := fun r => ∑ j, ∑ h ∈ (M r j).coeff.support, |C h|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.mem_univ r)
  have h7 := le_abs_self (C h)
  linarith

/-- Right translations shift a height by a constant, as there are finitely many cosets. -/
theorem exists_shift_of_height {K : Subgroup G} [K.Normal] [K.FiniteIndex] {ψ : K → ℝ}
    {φ : G → ℝ} (hφ : ∀ (k : K) g, φ (k * g) = ψ k + φ g) (h : G) :
    ∃ C, ∀ g, |φ (g * h) - φ g| ≤ C := by
  let : Fintype (G ⧸ K) := Subgroup.fintypeQuotientOfFiniteIndex
  refine ⟨∑ c : G ⧸ K, |φ (c.out * h) - φ c.out|, fun g => ?_⟩
  let c : G ⧸ K := g
  have hk : g * c.out⁻¹ ∈ K := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      QuotientGroup.out_eq', mul_inv_cancel]
  have e1 := hφ ⟨_, hk⟩ (c.out * h)
  have e2 := hφ ⟨_, hk⟩ c.out
  rw [show g * c.out⁻¹ * (c.out * h) = g * h by group] at e1
  rw [inv_mul_cancel_right] at e2
  rw [e1, e2, add_sub_add_left_eq_sub]
  exact Finset.single_le_sum (f := fun c : G ⧸ K => |φ (c.out * h) - φ c.out|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ c)

variable {D : Type*} [DivisionRing D] {ι : MonoidAlgebra ℚ G →+* D}

/-- The coefficients of a limit form a row of functions finite in slabs and bounded below that
solves the equations of the limit. -/
theorem exists_slabFinite_vecConv_eq [Fintype m] [Fintype n] {φ : G → ℝ}
    {F : ℝ → AddSubgroup D} (hF : IsHeightFiltration ι φ F)
    {u : m → D} {J : Matrix m n (MonoidAlgebra ℚ G)} {b : n → MonoidAlgebra ℚ G}
    (hu : ∀ j, ∑ i, u i * ι (J i j) = ι (b j)) (ha : ∀ r i, ∃ a, u i - ι a ∈ F r) :
    ∃ c : m → G → ℚ, (∀ i, IsSlabFinite φ (c i)) ∧ (∃ L : ℝ, ∀ i g, c i g ≠ 0 → L ≤ φ g) ∧
      vecConv c J = fun j g => (b j).coeff g := by
  classical
  choose a ha using ha
  obtain ⟨c, C, L, hc, hL⟩ := exists_limit_coeff hF ha
  refine ⟨c, fun i R => (a (R + C + 1) i).coeff.support.finite_toSet.subset fun g ⟨hg, hR⟩ => ?_,
    ⟨L, hL⟩, ?_⟩
  · rw [Finset.mem_coe, Finsupp.mem_support_iff, hc _ i g (by linarith [(abs_le.1 hR).2])]
    exact hg
  funext j g₀
  choose C₁ hC₁ using hF.mul_mem
  obtain ⟨C₂, hC₂⟩ := hF.le_of_mem
  let B : ℝ := ∑ i, |C₁ (J i j)|
  let Q : ℝ := ∑ i, ∑ h ∈ (J i j).coeff.support, |φ (g₀ * h⁻¹)|
  set r := |C| + B + |C₂| + |φ g₀| + Q + 1 with hr
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have e1 : vecConv c J j g₀ = vecConv (fun i g => (a r i).coeff g) J j g₀ := by
    simp only [vecConv, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h hh => ?_
    dsimp only
    have h1 := Finset.single_le_sum (f := fun h => |φ (g₀ * h⁻¹)|) (fun _ _ => abs_nonneg _) hh
    have h2 := Finset.single_le_sum (f := fun i => ∑ h ∈ (J i j).coeff.support, |φ (g₀ * h⁻¹)|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h3 := le_abs_self (φ (g₀ * h⁻¹))
    have h4 := le_abs_self C
    rw [hc r i _ (by linarith [abs_nonneg C₂, abs_nonneg (φ g₀)])]
  have e2 : vecConv (fun i g => (a r i).coeff g) J j g₀ = (∑ i, a r i * J i j).coeff g₀ := by
    simp [vecConv, conv_coeff, MonoidAlgebra.coeff_sum]
  have hmem : ι (∑ i, a r i * J i j - b j) ∈ F (r - B) := by
    rw [show ι (∑ i, a r i * J i j - b j) = -∑ i, (u i - ι (a r i)) * ι (J i j) by
      simp [sub_mul, Finset.sum_sub_distrib, hu]]
    refine neg_mem (sum_mem fun i _ => hF.antitone ?_ (hC₁ (J i j) r _ (ha r i)))
    have h1 := Finset.single_le_sum (f := fun i => |C₁ (J i j)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
    have h2 := le_abs_self (C₁ (J i j))
    simp only [B]
    linarith
  have e3 : (∑ i, a r i * J i j - b j).coeff g₀ = 0 := by
    by_contra hne
    have := hC₂ _ _ hmem g₀ (Finsupp.mem_support_iff.2 hne)
    linarith [le_abs_self C₂, le_abs_self (φ g₀), abs_nonneg C]
  rw [e1, e2]
  simpa [sub_eq_zero] using e3

/-- **Product criterion up to a relation.**  In a finitely generated residually finite solvable
group a family `x` lies in the subgroup generated by `y` when rows relate them that span in every
finite solvable quotient and are solvable there up to multiples of a relation `R` among the
`y - 1`, and finitely many elements of a division ring are limits for some height and its
negative such that on every coset the right ideal of `R` reaches `1 - τ` for some `τ` of height
zero and infinite order. -/
theorem mem_closure_of_relator [Group.FG G]
    (hres : ∀ g : G, g ≠ 1 →
      ∃ (L : Subgroup G) (_ : L.FiniteIndex) (d : ℕ), derivedSeries G d ≤ L ∧ g ∉ L)
    {κ : Type*} [Fintype n] [DecidableEq n] [Fintype l] [DecidableEq l] (x : n → G) (y : l → G)
    (ρ : Matrix κ n (MonoidAlgebra ℤ G)) (P : Matrix κ l (MonoidAlgebra ℤ G))
    (R : l → MonoidAlgebra ℤ G)
    (hrel : ∀ r, ∑ j, ρ r j * (MonoidAlgebra.single (x j) 1 - 1) =
      ∑ i, P r i * (MonoidAlgebra.single (y i) 1 - 1))
    (hR : ∑ i, R i * (MonoidAlgebra.single (y i) 1 - 1) = 0)
    (hspan : ∀ (S : Type) [Group S] [Finite S] [Group.IsSolvable S] (β : G →* S) (j : n),
      (Pi.single j 1 : n → MonoidAlgebra ℤ S) ∈
        Submodule.span (MonoidAlgebra ℤ S) (Set.range fun r i => mapDomainRingHom ℤ β (ρ r i)))
    (hsolve : ∀ (S : Type) [Group S] [Finite S] [Group.IsSolvable S] (β : G →* S),
      ∃ (w : n → l → MonoidAlgebra ℤ S) (z : κ → MonoidAlgebra ℤ S), ∀ r i,
        mapDomainRingHom ℤ β (P r i) =
          ∑ j, mapDomainRingHom ℤ β (ρ r j) * w j i + z r * mapDomainRingHom ℤ β (R i))
    (ι : MonoidAlgebra ℚ G →+* D)
    (happ : ∀ U : Finset D, ∃ (K₀ : Subgroup G) (_ : K₀.Normal) (_ : K₀.FiniteIndex) (d₀ : ℕ)
      (ψ : K₀ →* Multiplicative ℝ) (φ : G → ℝ) (F F' : ℝ → AddSubgroup D),
      derivedSeries G d₀ ≤ K₀ ∧ (∀ (k : K₀) g, φ (k * g) = (ψ k).toAdd + φ g) ∧
      IsHeightFiltration ι φ F ∧ IsHeightFiltration ι (-φ) F' ∧
      (∀ k ∈ K₀, ∃ C, ∀ r, ∀ d ∈ F r, ι (single k 1) * d ∈ F (r - C)) ∧
      (∀ c : G ⧸ K₀, ∃ (τ : K₀) (θ : K₀ →* Multiplicative ℤ) (v : l → MonoidAlgebra ℚ G),
        θ τ = Multiplicative.ofAdd 1 ∧ (∀ g : G, (g : G ⧸ K₀) = c → φ (g * τ) = φ g) ∧
          ∑ i, mapRingHom G (Int.castRingHom ℚ) (R i) * v i = 1 - MonoidAlgebra.single (τ : G) 1) ∧
        ∀ u ∈ U, (∀ g r, ∃ a, ι (single g 1) * u - ι a ∈ F r) ∧ ∀ r, ∃ a, u - ι a ∈ F' r)
    (k : n) : x k ∈ Subgroup.closure (Set.range y) := by
  classical
  obtain ⟨t, u, hu⟩ := exists_sum_mul_eq_single hres ρ hspan ι (fun U => by
    obtain ⟨K₀, hKn, hK₀, d₀, ψ, φ, F, F', hd₀, hφ, hF, -, hleft, -, hu⟩ := happ U
    exact ⟨K₀, hK₀, d₀, ψ, φ, F, hd₀, hφ, hF, hleft, fun v hv => (hu v hv).1⟩) k
  obtain ⟨K₀, hKn, hK₀, d₀, ψ, φ, F, F', hd₀, hφ, hF, hF', -, hcol, hap⟩ :=
    happ (Finset.univ.image u)
  have hshift : ∀ h, ∃ C, ∀ g, |φ (g * h) - φ g| ≤ C :=
    exists_shift_of_height (ψ := fun k => (ψ k).toAdd) hφ
  let J : Matrix t n (MonoidAlgebra ℚ G) := (toRat ρ).submatrix ((↑) : t → κ) id
  let Q : Matrix t l (MonoidAlgebra ℚ G) := (toRat P).submatrix ((↑) : t → κ) id
  let R' : Matrix Unit l (MonoidAlgebra ℚ G) := toRat (Matrix.of fun _ : Unit => R)
  let b : n → MonoidAlgebra ℚ G := Pi.single k 1
  have hshift' : ∀ h, ∃ C, ∀ g, |(-φ) (g * h) - (-φ) g| ≤ C := fun h => by
    obtain ⟨C, hC⟩ := hshift h
    refine ⟨C, fun g => ?_⟩
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]
    exact hC g
  -- the two expansions
  obtain ⟨cp, hcp, ⟨Lp, hLp⟩, hcpJ⟩ := exists_slabFinite_vecConv_eq hF hu (b := b) fun r i => by
    simpa [← MonoidAlgebra.one_def] using
      (hap _ (Finset.mem_image_of_mem u (Finset.mem_univ i))).1 1 r
  obtain ⟨cn, hcn', ⟨Ln, hLn⟩, hcnJ⟩ := exists_slabFinite_vecConv_eq hF' hu (b := b)
    fun r i => (hap _ (Finset.mem_image_of_mem u (Finset.mem_univ i))).2 r
  have hcn : ∀ i, IsSlabFinite φ (cn i) := fun i r => by simpa using hcn' i r
  have hd : ∀ i, IsSlabFinite φ ((cp - cn) i) := fun i => by
    rw [Pi.sub_apply, sub_eq_add_neg]
    exact (hcp i).add (hcn i).neg
  have hdJ : vecConv (cp - cn) J = 0 := by rw [vecConv_sub, hcpJ, hcnJ, sub_self]
  -- their difference is a multiple of the relation
  obtain ⟨z, hz, hzR⟩ := exists_eq_conv_of_hasStage hshift (R' ())
    (fun i => IsSlabFinite.vecConv hshift hd Q i) hcol fun S => by
    refine hasStage_of_forall_solvable hres K₀ hd₀ ψ hφ S _ fun K _ _ _ d hdK hK s hs h1 => ?_
    refine ⟨QuotientGroup.mk_surjective, fun g h hgh θ hk => ?_, ?_⟩
    · -- elements of one class differ by a commutator
      have e : ((g : G) : G ⧸ K) = h := congrArg Prod.fst hgh
      let Θ : K →* Multiplicative ℤ :=
        θ.comp ((MulAut.conjNormal (H := K₀) (s (g : G ⧸ K))⁻¹).toMonoidHom.comp
          (Subgroup.inclusion hK))
      have hab := congrArg (Abelianization.lift Θ) (congrArg Prod.snd hgh)
      simp only [classOf, Abelianization.lift_apply_of] at hab
      rw [show (⟨g⁻¹ * h, hk⟩ : K₀) =
        ((MulAut.conjNormal (H := K₀) (s (g : G ⧸ K))⁻¹).toMonoidHom.comp (Subgroup.inclusion hK))
          ((shiftElt s hs 1 g)⁻¹ * shiftElt s hs 1 h) from Subtype.ext ?_]
      · show Θ ((shiftElt s hs 1 g)⁻¹ * shiftElt s hs 1 h) = 1
        rw [map_mul, map_inv, hab, inv_mul_cancel]
      · simp [shiftElt, h1, e, mul_assoc]
    let ψK : Abelianization K → ℝ := fun a =>
      (Abelianization.lift (ψ.comp (Subgroup.inclusion hK)) a).toAdd
    have hadd : ∀ a b, ψK (a * b) = ψK a + ψK b := fun a b => by simp [ψK]
    have hφK : ∀ (k : K) g, φ (k * g) = ψK (Abelianization.of k) + φ g := fun k g => by
      simpa [ψK] using hφ (Subgroup.inclusion hK k) g
    obtain ⟨W, Z, hWZ⟩ := exists_solution_blockMat_relator hdK s hs
      (ρ.submatrix ((↑) : t → κ) id) (P.submatrix ((↑) : t → κ) id) R fun S _ _ _ β => by
        obtain ⟨w, z, h⟩ := hsolve S β
        exact ⟨w, fun r => z r, fun r i => h r i⟩
    let f : K →* Abelianization K := Abelianization.of
    let cv := classVec f s hs (cp - cn)
    have hcv : ∀ p, IsSlabFinite ψK (cv p) := fun p => (hd p.1).classFun h1 hφK p.2
    let X : (G ⧸ K) × Abelianization K → ℚ := fun x =>
      rowMul cv (Z.map (mapRingHom _ (Int.castRingHom ℚ))) ((), x.1) x.2
    refine ⟨X, finite_classes h1 hφK fun c =>
      IsSlabFinite.vecConv (exists_shift hadd) hcv _ ((), c), fun i => funext fun ⟨c, h⟩ => ?_⟩
    have hB : blockMat f s hs ℚ Q = blockMat f s hs ℚ J * W.map (mapRingHom _ (Int.castRingHom ℚ)) +
        Z.map (mapRingHom _ (Int.castRingHom ℚ)) * blockMat f s hs ℚ R' := by
      simp only [Q, J, R', toRat, Matrix.submatrix_map, blockMat_mapRingHom, f]
      rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _), hWZ]
    calc classFun f s hs (vecConv (cp - cn) Q i) (c, h)
        = classVec f s hs (vecConv (cp - cn) Q) (i, c) h := rfl
      _ = rowMul cv (blockMat f s hs ℚ Q) (i, c) h := by rw [classVec_vecConv h1 hφK hshift hd]
      _ = rowMul (rowMul cv (Z.map (mapRingHom _ (Int.castRingHom ℚ))))
            (blockMat f s hs ℚ R') (i, c) h := by
          rw [hB, rowMul_add, rowMul_mul, rowMul_mul,
            ← classVec_vecConv h1 hφK hshift hd, hdJ, classVec_zero, zero_rowMul, zero_add]
      _ = _ := by
          simp only [rowMul, classConv, X, blockMat_apply, Fintype.sum_prod_type,
            Fintype.sum_unique, Finset.sum_apply]
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 1
          funext h'
          simp only [Finset.sum_apply]
  -- move it to the two sides
  let zp : G → ℚ := fun g => if 0 ≤ φ g then z g else 0
  let Zp : Unit → G → ℚ := fun _ => zp
  let Zn : Unit → G → ℚ := fun _ => zp - z
  let e : l → G → ℚ := vecConv cp Q - vecConv Zp R'
  have he : e = vecConv cn Q - vecConv Zn R' := by
    have h1 : vecConv Zn R' = vecConv Zp R' - fun i => conv z (R' () i) := by
      funext i
      simp [vecConv, Zn, Zp, sub_conv]
    have hz' : (fun i => conv z (R' () i)) = vecConv (cp - cn) Q := (funext hzR).symm
    rw [show e = vecConv cp Q - vecConv Zp R' from rfl, h1, hz', vecConv_sub]
    abel
  have hzp : ∀ r g, Zp r g ≠ 0 → (0 : ℝ) ≤ φ g := fun _ g hg => by
    by_contra hlt
    exact hg (if_neg hlt)
  have hzn : ∀ r g, Zn r g ≠ 0 → (0 : ℝ) ≤ (-φ) g := fun _ g hg => by
    by_contra hlt
    exact hg (by simp [Zn, zp, if_pos (le_of_lt (neg_neg_iff_pos.1 (not_le.1 hlt)))])
  have hzps : ∀ r, IsSlabFinite φ (Zp r) := fun _ r => (hz r).subset fun g ⟨hg, hr⟩ =>
    ⟨fun h => hg (by simp [Zp, zp, h]), hr⟩
  have hes : ∀ i, IsSlabFinite φ (e i) := fun i => by
    simp only [e, sub_eq_add_neg]
    exact (IsSlabFinite.vecConv hshift hcp Q i).add (IsSlabFinite.vecConv hshift hzps R' i).neg
  obtain ⟨L₁, hL₁⟩ := exists_le_of_vecConv hshift hLp Q
  obtain ⟨L₂, hL₂⟩ := exists_le_of_vecConv hshift hzp R'
  obtain ⟨L₃, hL₃⟩ := exists_le_of_vecConv hshift' hLn Q
  obtain ⟨L₄, hL₄⟩ := exists_le_of_vecConv hshift' hzn R'
  have hfin : ∀ i, (Function.support (e i)).Finite := fun i => by
    refine (hes i (|L₁| + |L₂| + |L₃| + |L₄|)).subset fun g hg => ⟨hg, abs_le.2 ⟨?_, ?_⟩⟩
    · by_contra hlt
      refine hg ?_
      simp only [e, Pi.sub_apply]
      rw [show vecConv cp Q i g = 0 from by_contra fun h => by
          linarith [hL₁ i g h, neg_abs_le L₁, abs_nonneg L₂, abs_nonneg L₃, abs_nonneg L₄],
        show vecConv Zp R' i g = 0 from by_contra fun h => by
          linarith [hL₂ i g h, neg_abs_le L₂, abs_nonneg L₁, abs_nonneg L₃, abs_nonneg L₄],
        sub_zero]
    · by_contra hlt
      refine hg ?_
      simp only [he, Pi.sub_apply]
      rw [show vecConv cn Q i g = 0 from by_contra fun h => by
          have := hL₃ i g h
          simp only [Pi.neg_apply] at this
          linarith [neg_abs_le L₃, abs_nonneg L₁, abs_nonneg L₂, abs_nonneg L₄],
        show vecConv Zn R' i g = 0 from by_contra fun h => by
          have := hL₄ i g h
          simp only [Pi.neg_apply] at this
          linarith [neg_abs_le L₄, abs_nonneg L₁, abs_nonneg L₂, abs_nonneg L₃], sub_zero]
  let E : l → MonoidAlgebra ℚ G := fun i =>
    MonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (e i) (hfin i))
  -- the relations give the element
  let Xc : Matrix n Unit (MonoidAlgebra ℚ G) :=
    Matrix.of fun j _ => MonoidAlgebra.single (x j) 1 - 1
  let Yc : Matrix l Unit (MonoidAlgebra ℚ G) :=
    Matrix.of fun i _ => MonoidAlgebra.single (y i) 1 - 1
  have hQY : Q * Yc = J * Xc := by
    ext r _ : 1
    simpa [Q, J, Xc, Yc, toRat, Matrix.mul_apply, map_sum] using
      (congrArg (mapRingHom G (Int.castRingHom ℚ)) (hrel r.1)).symm
  have hRY : R' * Yc = 0 := by
    ext _ _ : 1
    simpa [R', Yc, toRat, Matrix.mul_apply, map_sum] using
      congrArg (mapRingHom G (Int.castRingHom ℚ)) hR
  have key : vecConv e Yc = vecConv (fun j g => (b j).coeff g) Xc := by
    rw [show e = vecConv cp Q - vecConv Zp R' from rfl, vecConv_sub, ← vecConv_mul, ← vecConv_mul,
      hQY, hRY, vecConv_mul, hcpJ, vecConv_matrix_zero, sub_zero]
  have keyE : ∑ i, E i * (MonoidAlgebra.single (y i) 1 - 1) =
      MonoidAlgebra.single (x k) (1 : ℚ) - 1 := by
    ext g
    have h := congrFun (congrFun key ()) g
    have hE : ∀ i, e i = fun g => (E i).coeff g := fun i => by
      funext g
      rfl
    simp only [vecConv, hE, conv_coeff, Finset.sum_apply, Xc, Yc, Matrix.of_apply] at h
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, h,
      Finset.sum_eq_single k (fun j _ hj => by simp [b, hj]) (by simp)]
    simp [b]
  refine mem_of_single_sub_one_mem (A := Subgroup.closure (Set.range y)) ?_
  rw [← keyE]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _
    (Ideal.subset_span ⟨y i, Subgroup.subset_closure (Set.mem_range_self i), rfl⟩)

end TwistedAlexanderB.Detection
