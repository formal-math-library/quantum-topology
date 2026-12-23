import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.DegreeBridge
import Canon.Lemmas.SatakeTheory.PinningPart2.CofinalBase

/-!
# The cocharacters of a family of lowest vectors

For a group and its pinned dual group: a minimal dominant cocharacter `μ q` in each class modulo
the coroots and a sum `θ` of quasi-minuscule cocharacters that is, as a weight of the dual group,
non-zero on every component of the Dynkin diagram. Finitely many cocharacters lie below finitely
many `μ q + n θ` for all large `n`, and a property of the `μ q` that survives adding a
quasi-minuscule cocharacter holds of all `μ q + n θ`.

## Main results

* `SatakeTheory.exists_topFamilyCocharacters`.
-/

noncomputable section

open HopfAlgebra Module RootPairing

universe u

namespace SatakePackage.RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base)

/-- A point of the cone that lies above every simple coroot has multiples above every member of
the lattice. -/
theorem exists_nsmul_sub_mem {θ : N} (h0 : θ ∈ b.corootCone)
    (hθ : ∀ j ∈ b.support, θ - P.coroot j ∈ b.corootCone) {x : N}
    (hx : x ∈ AddSubgroup.closure (P.coroot '' b.support)) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → n • θ - x ∈ b.corootCone ∧ n • θ + x ∈ b.corootCone := by
  induction hx using AddSubgroup.closure_induction with
  | zero => exact ⟨0, fun n _ => by simpa using nsmul_mem h0 n⟩
  | mem y hy =>
    obtain ⟨j, hj, rfl⟩ := hy
    refine ⟨1, fun n hn => ⟨?_, add_mem (nsmul_mem h0 n) (b.coroot_mem_corootCone hj)⟩⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_nsmul, one_nsmul, add_sub_right_comm]
    exact add_mem (hθ j hj) (nsmul_mem h0 m)
  | neg y _ hy => exact hy.imp fun _ h n hn => by simpa [sub_eq_add_neg] using (h n hn).symm
  | add y z _ _ hy hz =>
    obtain ⟨n₁, h₁⟩ := hy
    obtain ⟨n₂, h₂⟩ := hz
    refine ⟨n₁ + n₂, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h1 := h₁ (n₁ + m) (by omega)
    have h2 := h₂ n₂ le_rfl
    refine ⟨?_, ?_⟩
    · convert add_mem h1.1 h2.1 using 1
      simp only [add_nsmul]
      abel
    · convert add_mem h1.2 h2.2 using 1
      simp only [add_nsmul]
      abel

/-- Every class modulo the coroots has a minimal dominant member. -/
theorem exists_minimal_dominant_sub_mem [Finite ι] [P.IsReduced] (y : N) :
    ∃ μ, b.IsDominantCoweight μ ∧
      (∀ x, b.IsDominantCoweight x → μ - x ∈ b.corootCone → x = μ) ∧
      μ - y ∈ AddSubgroup.closure (P.coroot '' b.support) := by
  obtain ⟨w, hw, hd⟩ := b.exists_isDominantCoweight_apply y
  obtain ⟨μ, -, hμ, hle, hmin⟩ := b.exists_minimal_sub_mem (fun _ => True) trivial hd
  refine ⟨μ, hμ, fun x => hmin x trivial, ?_⟩
  have hcl : ∀ z ∈ b.corootCone, z ∈ AddSubgroup.closure (P.coroot '' b.support) :=
    fun z hz => AddSubgroup.le_closure_toAddSubmonoid _ hz
  have h1 := hcl _ (b.sub_apply_mem_corootCone hd (inv_mem hw))
  rw [← LinearEquiv.mul_apply, inv_mul_cancel, LinearEquiv.coe_one, id_eq] at h1
  convert sub_mem h1 (hcl _ hle) using 1
  abel

/-- A dominant coweight above every simple coroot is non-zero on every component. -/
theorem mem_of_reach [Fintype ι] {θ : N}
    (hθ : ∀ j ∈ b.support, θ - P.coroot j ∈ b.corootCone) {J : Set ι}
    (hJ : ∀ j ∈ b.support, P.root' j θ ≠ 0 → j ∈ J)
    (hclosed : ∀ i ∈ b.support, ∀ j ∈ b.support, i ∈ J → P.pairing i j ≠ 0 → j ∈ J) :
    ∀ j ∈ b.support, j ∈ J := by
  classical
  have : IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  intro j₀ hj₀
  by_contra hj₀J
  obtain ⟨c, hc0, hc⟩ := b.mem_corootCone_iff_int.1 (by
    simpa using add_mem (hθ j₀ hj₀) (b.coroot_mem_corootCone hj₀) : θ ∈ b.corootCone)
  obtain ⟨d, hd0, hd⟩ := b.mem_corootCone_iff_int.1 (hθ j₀ hj₀)
  have hcj : 1 ≤ c ⟨j₀, hj₀⟩ := by
    have := congrFun (b.eq_of_sum_zsmul_eq (c := c) (d := d + Pi.single ⟨j₀, hj₀⟩ 1) (by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hc, hd, Pi.single_apply,
        ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        sub_add_cancel])) ⟨j₀, hj₀⟩
    simp only [Pi.add_apply, Pi.single_eq_same] at this
    linarith [hd0 ⟨j₀, hj₀⟩]
  -- the part of `θ` outside `J` pairs with every simple root to zero
  set c' : b.support → ℤ := fun i => if (i : ι) ∈ J then 0 else c i with hc'
  set x := ∑ i, c' i • P.coroot i with hx
  have hzero : ∀ q ∈ b.support, P.root' q x = 0 := by
    intro q hq
    rw [hx, b.root'_sum_zsmul c' ⟨q, hq⟩]
    by_cases hqJ : q ∈ J
    · refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : (i : ι) ∈ J
      · simp [hc', hi]
      · rw [show P.pairing q i = 0 from not_not.1 fun h => hi (hclosed q hq i i.2 hqJ h), mul_zero]
    · have h := not_not.1 fun h => hqJ (hJ q hq h)
      rw [← hc, b.root'_sum_zsmul c ⟨q, hq⟩] at h
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
      by_cases hi : (i : ι) ∈ J
      · rw [show P.pairing q i = 0 from not_not.1 fun h =>
          hqJ (hclosed i i.2 q hq hi fun e => h (P.pairing_eq_zero_iff.1 e)), mul_zero, mul_zero]
      · simp [hc', hi]
  have hall : ∀ i, P.root' i x = 0 := fun i => by
    obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int i
    show P.toLinearMap (P.root i) x = 0
    rw [hf, map_sum P.toLinearMap, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun q hq => by
      rw [map_zsmul, LinearMap.smul_apply, show P.toLinearMap (P.root q) x = 0 from hzero q hq,
        smul_zero]
  have hx0 : x = 0 := by
    by_contra hne
    refine (P.flip.rootForm_pos_of_ne_zero ?_ hne).ne' ?_
    · exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · rw [RootPairing.rootForm_apply_apply]
      exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left (hall i) _
  have := congrFun (b.eq_of_sum_zsmul_eq (c := c') (d := 0) (by rw [← hx, hx0]; simp)) ⟨j₀, hj₀⟩
  simp only [hc', if_neg hj₀J, Pi.zero_apply] at this
  omega

end SatakePackage.RootPairing.Base

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

open SatakePackage

/-- A property kept by adding each member of `L` is kept by adding multiples of its sum. -/
theorem forall_add_nsmul_sum {A : Type*} [AddCommMonoid A] (p q : A → Prop) (L : List A)
    (hq : ∀ θ ∈ L, ∀ μ, q μ → q (θ + μ)) (hp : ∀ θ ∈ L, ∀ μ, q μ → p μ → p (θ + μ)) {μ : A}
    (hμ : p μ) (hqμ : q μ) (n : ℕ) : p (μ + n • L.sum) := by
  have key : ∀ (l : List A), (∀ θ ∈ l, θ ∈ L) → ∀ ν, q ν → p ν → q (ν + l.sum) ∧ p (ν + l.sum) := by
    intro l
    induction l with
    | nil => simpa using fun ν h h' => ⟨h, h'⟩
    | cons θ l ih =>
      intro hl ν h h'
      obtain ⟨h1, h2⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) ν h h'
      rw [List.sum_cons, add_left_comm]
      exact ⟨hq θ (hl θ List.mem_cons_self) _ h1, hp θ (hl θ List.mem_cons_self) _ h1 h2⟩
  suffices h : q (μ + n • L.sum) ∧ p (μ + n • L.sum) from h.2
  induction n with
  | zero => simpa using ⟨hqμ, hμ⟩
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc]
    exact key L (fun _ h => h) _ ih.1 ih.2

/-- Finitely many cocharacters lie below finitely many members of the family. -/
theorem exists_dominanceLE_add_nsmul {M N A : Type*} [AddCommGroup M] [AddCommGroup N] {ι : Type*}
    {P : RootPairing ι ℤ M N} {b : P.Base} [AddCommGroup A] (e : N ≃+ A) (le : A → A → Prop)
    (μ₀ : N → N) (hle : ∀ l m, m - l ∈ b.corootCone → le (e l) (e m))
    (hμ : ∀ y, μ₀ y - y ∈ AddSubgroup.closure (P.coroot '' b.support)) {θ : N}
    (h0 : θ ∈ b.corootCone) (hθ : ∀ j ∈ b.support, θ - P.coroot j ∈ b.corootCone) (F : Finset A) :
    ∃ (Q : Finset (N ⧸ AddSubgroup.closure (P.coroot '' b.support))) (n₀ : ℕ), ∀ y ∈ F, ∃ q ∈ Q,
      QuotientAddGroup.mk (e.symm y) = q ∧ ∀ n, n₀ ≤ n → le y (e (μ₀ q.out + n • θ)) := by
  classical
  have key : ∀ y : A, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → le y (e (μ₀ (QuotientAddGroup.mk (e.symm y) :
      N ⧸ AddSubgroup.closure (P.coroot '' b.support)).out + n • θ)) := by
    intro y
    set q : N ⧸ AddSubgroup.closure (P.coroot '' b.support) := QuotientAddGroup.mk (e.symm y)
    obtain ⟨n₀, hn₀⟩ := b.exists_nsmul_sub_mem h0 hθ (x := μ₀ q.out - e.symm y) (by
      have := QuotientAddGroup.eq.1 q.out_eq'
      convert add_mem (hμ q.out) (neg_mem this) using 1
      abel)
    refine ⟨n₀, fun n hn => ?_⟩
    have h := hle (e.symm y) (μ₀ q.out + n • θ) (by
      rw [add_sub_right_comm, add_comm]
      exact (hn₀ n hn).2)
    rwa [e.apply_symm_apply] at h
  choose n₀ hn₀ using key
  exact ⟨F.image fun y => QuotientAddGroup.mk (e.symm y), F.sup n₀, fun y hy =>
    ⟨_, Finset.mem_image_of_mem _ hy, rfl, fun n hn => hn₀ y n ((Finset.le_sup hy).trans hn)⟩⟩

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : Pinning k H X} {Hd : Type u} [CommRing Hd]
  [HopfAlgebra k Hd] {Pd : Pinning k Hd (Module.Dual ℤ X)}

/-- **The cocharacters of a cofinal family of lowest vectors.** -/
theorem exists_topFamilyCocharacters (hG : IsReductive k H) (hdual : P.IsDual Pd) :
    ∃ (ι : Type u) (_ : Fintype ι) (R : RootDatum ι (Module.Dual ℤ X) X) (b : R.Base),
      Pd.HasBasedRootDatum R b ∧ evalDegree k P.twoRho = twoRhoCheckMap k b ∧
      ∃ (μ : Module.Dual ℤ X ⧸ AddSubgroup.closure (R.root '' b.support) → Module.Dual ℤ X)
        (L : List (Module.Dual ℤ X)),
        (∀ q, QuotientAddGroup.mk (μ q) = q ∧ P.IsDominant (μ q).toAddMonoidHom ∧
          (∀ l, P.IsDominant l → P.DominanceLE l (μ q).toAddMonoidHom →
            l = (μ q).toAddMonoidHom) ∧
          ∀ j ∈ b.support, 0 ≤ R.coroot' j (μ q)) ∧
        (∀ θ ∈ L, θ.toAddMonoidHom ≠ 0 ∧ P.IsDominant θ.toAddMonoidHom ∧
          P.DominanceLE 0 θ.toAddMonoidHom ∧
          ∀ l, P.IsDominant l → P.DominanceLE l θ.toAddMonoidHom →
            l = 0 ∨ l = θ.toAddMonoidHom) ∧
        (∀ j ∈ b.support, 0 ≤ R.coroot' j L.sum) ∧
        L.sum ∈ AddSubgroup.closure (R.root '' b.support) ∧
        (∀ J : Set ι, (∀ j ∈ b.support, R.coroot' j L.sum ≠ 0 → j ∈ J) →
          (∀ i ∈ b.support, ∀ j ∈ b.support, i ∈ J → R.pairing i j ≠ 0 → j ∈ J) →
          ∀ j ∈ b.support, j ∈ J) ∧
        ∀ F : Finset (X →+ ℤ), ∃ (Q : Finset _) (n₀ : ℕ), ∀ y ∈ F, ∃ q ∈ Q,
          QuotientAddGroup.mk y.toIntLinearMap = q ∧
          ∀ n, n₀ ≤ n → P.DominanceLE y (μ q + n • L.sum).toAddMonoidHom := by
  classical
  obtain ⟨ι, _, R, b, hev, hR, hRd⟩ := hdual
  have := Fintype.ofFinite ι
  have := hG.1
  have : Algebra.FiniteType k H := inferInstance
  have := (SatakeCategory.exists_rootDecomposition_pinning hG hR).1
  obtain ⟨hco, hdom, hle⟩ := P.toBorelTorus.cocharacter_data hG hev hR
  have hcoL : ∀ (i : ι) (l : Module.Dual ℤ X), R.root' i l = l (R.root i) :=
    fun i l => hev _ l
  have hdom' : ∀ l : Module.Dual ℤ X, P.IsDominant l.toAddMonoidHom ↔ b.IsDominantCoweight l :=
    fun l => (hdom l).trans ⟨fun h i hi => by rw [hcoL]; exact h ⟨i, hi⟩,
      fun h i => by rw [← hcoL]; exact h i i.2⟩
  have hcone : ∀ z ∈ b.corootCone, ∀ l : X →+ ℤ,
      z.toAddMonoidHom = l → l ∈ AddSubmonoid.closure P.positiveCoroots := by
    intro z hz
    induction hz using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      rintro _ rfl
      exact AddSubmonoid.subset_closure ⟨R.root i,
        P.toBorelTorus.simpleRoots_subset (hR.image_support ▸ Set.mem_image_of_mem _ hi),
        (hco ⟨i, hi⟩).1⟩
    | zero => rintro _ rfl; exact zero_mem _
    | add y y' _ _ hy hy' =>
      rintro _ rfl
      exact add_mem (hy _ rfl) (hy' _ rfl)
  have hleP : ∀ l m : Module.Dual ℤ X, m - l ∈ b.corootCone →
      P.DominanceLE l.toAddMonoidHom m.toAddMonoidHom := fun l m h => hcone _ h _ rfl
  have hmin : ∀ {μ : Module.Dual ℤ X} {p : (X →+ ℤ) → Prop},
      (∀ x, b.IsDominantCoweight x → μ - x ∈ b.corootCone → p x.toAddMonoidHom) →
      ∀ l, P.IsDominant l → P.DominanceLE l μ.toAddMonoidHom → p l := fun h l hl hlμ =>
    h l.toIntLinearMap ((hdom' l.toIntLinearMap).1 hl) (hle l.toIntLinearMap _ hlμ)
  choose μ₀ hμ₀ hμmin hμcl using b.exists_minimal_dominant_sub_mem
  choose θ h0 hθd hθcone hθmin hθle using b.exists_quasiMinimal_sub_coroot_mem
  let L := Finset.univ.toList.map θ
  have hsum : L.sum = ∑ i, θ i := Finset.sum_map_toList _ _
  have hLj : ∀ j ∈ b.support, L.sum - R.coroot j ∈ b.corootCone := fun j hj => by
    rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : b.support)),
      add_sub_right_comm]
    exact add_mem (hθle ⟨j, hj⟩) (sum_mem fun i _ => hθcone i)
  have hL0 : L.sum ∈ b.corootCone := hsum ▸ sum_mem fun i _ => hθcone i
  refine ⟨ι, inferInstance, R.flip, b.flip, hRd,
    evalDegree_twoRho_eq_twoRhoCheckMap hG hev hR, fun q => μ₀ q.out, L,
    fun q => ⟨?_, (hdom' _).2 (hμ₀ _), hmin fun x hx hxle => by rw [hμmin _ x hx hxle],
      hμ₀ q.out⟩, ?_, fun j hj => ?_, AddSubgroup.le_closure_toAddSubmonoid _ hL0,
    fun J hJ hclosed => b.mem_of_reach hLj hJ fun i hi j hj hiJ h =>
      hclosed i hi j hj hiJ fun e => h (R.pairing_eq_zero_iff.1 e), fun F => ?_⟩
  · refine (QuotientAddGroup.eq.2 ?_).trans q.out_eq'
    show -μ₀ q.out + q.out ∈ AddSubgroup.closure (R.coroot '' b.support)
    rw [neg_add_eq_sub, ← neg_sub]
    exact neg_mem (hμcl q.out)
  · intro t ht
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ht
    refine ⟨fun e => h0 i (LinearMap.toAddMonoidHom_injective e), (hdom' _).2 (hθd i),
      hleP 0 (θ i) (by simpa using hθcone i), hmin fun x hx hxle => ?_⟩
    rcases hθmin i x hx hxle with rfl | rfl
    exacts [.inl rfl, .inr rfl]
  · show 0 ≤ R.root' j L.sum
    rw [hsum, map_sum]
    exact Finset.sum_nonneg fun i _ => hθd i j hj
  · exact exists_dominanceLE_add_nsmul (addMonoidHomLequivInt ℤ).symm.toAddEquiv P.DominanceLE μ₀
      hleP hμcl hL0 hLj F

end SatakePackage.SatakeTheory

end
