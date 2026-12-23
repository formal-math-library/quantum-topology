import Canon.Lemmas.Soergel.Internal
import Canon.Lemmas.Soergel.KoszulQuotient
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.StdBasis

/-!
# Comparing Koszul resolutions by maps of degree zero

A Koszul complex on a graded module with a homogeneous basis that is exact over an augmentation
maps to every other such complex by a chain map of degree zero over the identity, and a chain map
to itself over zero is null homotopic by a homotopy of degree zero.  So two of them are homotopy
equivalent by maps of degree zero, which are linear over the graded ring.

## Main results

* `Soergel.KoszulModel.exists_homotopyEquiv`: the comparison.
-/

noncomputable section

namespace Soergel

/-- A Koszul complex of commuting homogeneous operators on a graded module over a graded ring,
with a homogeneous basis of the module and an augmentation. -/
structure KoszulModel {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (G : ℤ → Submodule k A) (Q : Type) [AddCommGroup Q] [Module A Q] where
  /-- The number of operators. -/
  n : ℕ
  /-- The module. -/
  V : Type
  [addCommGroup : AddCommGroup V]
  [module : Module A V]
  [moduleBase : Module k V]
  [tower : IsScalarTower k A V]
  /-- The graded pieces of the module. -/
  P : ℤ → Submodule k V
  isInternal : DirectSum.IsInternal P
  smul_mem : ∀ p q a v, a ∈ G p → v ∈ P q → a • v ∈ P (p + q)
  /-- The operators. -/
  θ : Fin n → V →ₗ[A] V
  /-- The degrees of the operators. -/
  w : Fin n → ℤ
  θ_mem : ∀ t q v, v ∈ P q → θ t v ∈ P (q + w t)
  θ_comm : ∀ s t, θ s ∘ₗ θ t = θ t ∘ₗ θ s
  /-- The index of the basis. -/
  B : Type
  /-- The basis. -/
  basis : Module.Basis B A V
  /-- The degrees of the basis. -/
  deg : B → ℤ
  basis_mem : ∀ e, basis e ∈ P (deg e)
  /-- The augmentation. -/
  aug : V →ₗ[A] Q
  aug_θ : ∀ t v, aug (θ t v) = 0

namespace KoszulModel

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A] {G : ℤ → Submodule k A}
  {Q : Type} [AddCommGroup Q] [Module A Q] (X Y : KoszulModel G Q)

instance : AddCommGroup X.V := X.addCommGroup
instance : Module A X.V := X.module
instance : Module k X.V := X.moduleBase
instance : IsScalarTower k A X.V := X.tower

/-- The chains. -/
abbrev Chains : Type := Finset (Fin X.n) → X.V

/-- The chains of Koszul degree `l` and total degree `j`. -/
def piece (l j : ℤ) : Submodule k X.Chains :=
  Submodule.pi Set.univ fun I : Finset (Fin X.n) =>
    if (I.card : ℤ) = l then X.P (j - ∑ t ∈ I, X.w t) else ⊥

/-- The Koszul differential. -/
def d : X.Chains →ₗ[A] X.Chains := koszulDiff X.θ

variable {X}

theorem mem_piece {l j : ℤ} {f : X.Chains} :
    f ∈ X.piece l j ↔ ∀ I : Finset (Fin X.n),
      ((I.card : ℤ) = l → f I ∈ X.P (j - ∑ t ∈ I, X.w t)) ∧ ((I.card : ℤ) ≠ l → f I = 0) := by
  simp only [piece, Submodule.mem_pi, Set.mem_univ, forall_true_left]
  refine forall_congr' fun I => ?_
  by_cases h : (I.card : ℤ) = l <;> simp [h]

theorem d_d (f : X.Chains) : X.d (X.d f) = 0 := koszulDiff_koszulDiff X.θ X.θ_comm f

theorem d_mem {l j : ℤ} {f : X.Chains} (hf : f ∈ X.piece l j) : X.d f ∈ X.piece (l - 1) j := by
  rw [mem_piece] at hf ⊢
  intro J
  simp only [d, koszulDiff, LinearMap.coe_mk, AddHom.coe_mk]
  refine ⟨fun hJ => Submodule.sum_mem _ fun i hi => zsmul_mem ?_ _, fun hJ => ?_⟩
  · have hi' := Finset.mem_compl.mp hi
    have hc : ((insert i J).card : ℤ) = l := by
      rw [Finset.card_insert_of_notMem hi']
      push_cast
      omega
    have h := X.θ_mem i _ _ ((hf (insert i J)).1 hc)
    rwa [Finset.sum_insert hi', show j - (X.w i + ∑ t ∈ J, X.w t) + X.w i =
      j - ∑ t ∈ J, X.w t by ring] at h
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [(hf (insert i J)).2 (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)]
                                push_cast
                                omega), map_zero, smul_zero]

/-- A chain of degree zero is a cycle. -/
theorem d_eq_zero {j : ℤ} {f : X.Chains} (hf : f ∈ X.piece 0 j) : X.d f = 0 :=
  funext fun I => ((mem_piece.mp (d_mem hf)) I).2 (by omega)

theorem aug_d_empty (f : X.Chains) : X.aug (X.d f ∅) = 0 := by
  simp [d, koszulDiff, X.aug_θ]

theorem smul_piece {l p j : ℤ} {a : A} (ha : a ∈ G p) {f : X.Chains} (hf : f ∈ X.piece l j) :
    a • f ∈ X.piece l (p + j) := by
  rw [mem_piece] at hf ⊢
  refine fun I => ⟨fun hI => ?_, fun hI => by rw [Pi.smul_apply, (hf I).2 hI, smul_zero]⟩
  rw [add_sub_assoc]
  exact X.smul_mem _ _ a _ ha ((hf I).1 hI)

variable (X) in
/-- The projection onto the chains of one degree. -/
def projChains (l j : ℤ) (f : X.Chains) : X.Chains := fun I =>
  if (I.card : ℤ) = l then Internal.proj X.P X.isInternal (j - ∑ t ∈ I, X.w t) (f I) else 0

theorem projChains_mem (l j : ℤ) (f : X.Chains) : X.projChains l j f ∈ X.piece l j :=
  mem_piece.mpr fun I => ⟨fun h => by rw [projChains, if_pos h]; exact Internal.proj_mem _ _ _ _,
    fun h => by rw [projChains, if_neg h]⟩

theorem projChains_of_mem {l j : ℤ} {f : X.Chains} (hf : f ∈ X.piece l j) :
    X.projChains l j f = f := by
  funext I
  by_cases h : (I.card : ℤ) = l
  · rw [projChains, if_pos h, Internal.proj_of_mem _ _ ((mem_piece.mp hf I).1 h)]
  · rw [projChains, if_neg h, (mem_piece.mp hf I).2 h]

theorem proj_θ (t : Fin X.n) (q : ℤ) (v : X.V) :
    Internal.proj X.P X.isInternal (q + X.w t) (X.θ t v) =
      X.θ t (Internal.proj X.P X.isInternal q v) := by
  refine Internal.induction_of_isInternal X.P X.isInternal
    (motive := fun v => Internal.proj X.P X.isInternal (q + X.w t) (X.θ t v) =
      X.θ t (Internal.proj X.P X.isInternal q v)) (by simp) (fun i v hv => ?_)
    (fun x y hx hy => by simp only [map_add, hx, hy]) v
  by_cases h : q = i
  · subst h
    rw [Internal.proj_of_mem _ _ (X.θ_mem t _ v hv), Internal.proj_of_mem _ _ hv]
  · rw [Internal.proj_of_mem_ne _ _ (fun h' => h (by omega)) (X.θ_mem t _ v hv),
      Internal.proj_of_mem_ne _ _ h hv, map_zero]

theorem d_projChains (l j : ℤ) (f : X.Chains) :
    X.d (X.projChains (l + 1) j f) = X.projChains l j (X.d f) := by
  funext J
  simp only [d, projChains, koszulDiff, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hJ : (J.card : ℤ) = l
  · rw [if_pos hJ, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_compl.mp hi
    rw [if_pos (by rw [Finset.card_insert_of_notMem hi']; push_cast; omega), map_zsmul,
      Finset.sum_insert hi', ← proj_θ]
    congr 2
    ring_nf
  · rw [if_neg hJ]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [if_neg (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)]; push_cast; omega),
      map_zero, smul_zero]

/-- A boundary of one degree is the boundary of a chain of one degree. -/
theorem exists_mem_piece_d_eq {l j : ℤ} {f g : X.Chains} (hf : f ∈ X.piece l j) (h : X.d g = f) :
    ∃ g' ∈ X.piece (l + 1) j, X.d g' = f :=
  ⟨_, projChains_mem (l + 1) j g, by rw [d_projChains, h, projChains_of_mem hf]⟩

variable (X) in
/-- The index of the basis of the chains. -/
abbrev Index : Type := Σ _ : Finset (Fin X.n), X.B

variable (X) in
/-- The basis of the chains. -/
def chainBasis : Module.Basis X.Index A X.Chains := Pi.basis fun _ => X.basis

variable (X) in
/-- The total degree of an element of the basis of the chains. -/
def degree (x : X.Index) : ℤ := X.deg x.2 + ∑ t ∈ x.1, X.w t

theorem chainBasis_apply (I : Finset (Fin X.n)) (e : X.B) :
    X.chainBasis ⟨I, e⟩ = Pi.single I (X.basis e) :=
  Pi.basis_apply _ _

theorem chainBasis_mem (x : X.Index) : X.chainBasis x ∈ X.piece x.1.card (X.degree x) := by
  obtain ⟨I, e⟩ := x
  rw [chainBasis_apply, mem_piece]
  intro J
  by_cases hJ : J = I
  · subst hJ
    simp only [Pi.single_eq_same, ne_eq, not_true_eq_false, false_imp_iff, and_true]
    intro _
    simpa [degree] using X.basis_mem e
  · simp [Pi.single_eq_of_ne hJ]

theorem chainBasis_repr (f : X.Chains) (I : Finset (Fin X.n)) (e : X.B) :
    X.chainBasis.repr f ⟨I, e⟩ = X.basis.repr (f I) e :=
  Pi.basis_repr _ _ _

theorem repr_of_mem_piece_ne {l j : ℤ} {f : X.Chains} (hf : f ∈ X.piece l j) {x : X.Index}
    (hx : (x.1.card : ℤ) ≠ l) : X.chainBasis.repr f x = 0 := by
  rw [show x = ⟨x.1, x.2⟩ from rfl, chainBasis_repr, (mem_piece.mp hf x.1).2 hx, map_zero]
  rfl

/-- Maps that agree on the basis in one Koszul degree agree on the chains of that degree. -/
theorem apply_eq_of_basis {W : Type} [AddCommGroup W] [Module A W] {l j : ℤ}
    (F F' : X.Chains →ₗ[A] W)
    (h : ∀ x : X.Index, (x.1.card : ℤ) = l → F (X.chainBasis x) = F' (X.chainBasis x))
    {f : X.Chains} (hf : f ∈ X.piece l j) : F f = F' f := by
  rw [← X.chainBasis.linearCombination_repr f, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [map_smul, map_smul, h x]
  by_contra hne
  exact Finsupp.mem_support_iff.mp hx (repr_of_mem_piece_ne hf hne)

variable (hG : DirectSum.IsInternal G)
include hG

theorem proj_smul {i : ℤ} (q : ℤ) (a : A) {v : X.V} (hv : v ∈ X.P i) :
    Internal.proj X.P X.isInternal q (a • v) = Internal.proj G hG (q - i) a • v := by
  refine Internal.induction_of_isInternal G hG
    (motive := fun a => Internal.proj X.P X.isInternal q (a • v) =
      Internal.proj G hG (q - i) a • v) (by simp) (fun p a ha => ?_)
    (fun x y hx hy => by simp only [add_smul, map_add, hx, hy]) a
  by_cases h : q - i = p
  · subst h
    rw [Internal.proj_of_mem G hG ha]
    have := X.smul_mem _ _ a v ha hv
    rw [sub_add_cancel] at this
    exact Internal.proj_of_mem _ _ this
  · rw [Internal.proj_of_mem_ne G hG h ha, zero_smul,
      Internal.proj_of_mem_ne _ _ (fun h' => h (by omega)) (X.smul_mem _ _ a v ha hv)]

/-- The coordinates of a homogeneous element are homogeneous. -/
theorem repr_mem {q : ℤ} {v : X.V} (hv : v ∈ X.P q) (e : X.B) :
    X.basis.repr v e ∈ G (q - X.deg e) := by
  classical
  have h : X.basis.repr v e = Internal.proj G hG (q - X.deg e) (X.basis.repr v e) := by
    have hsum : v = ∑ i ∈ (X.basis.repr v).support,
        Internal.proj G hG (q - X.deg i) (X.basis.repr v i) • X.basis i := by
      conv_lhs => rw [← Internal.proj_of_mem X.P X.isInternal hv,
        ← X.basis.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => proj_smul hG q _ (X.basis_mem i)
    conv_lhs => rw [hsum]
    simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply, Finset.sum_ite_eq']
    split_ifs with he
    · rfl
    · rw [Finsupp.notMem_support_iff.mp he, map_zero]
  rw [h]
  exact Internal.proj_mem G hG _ _

/-- A linear map that is homogeneous on the basis in one Koszul degree is homogeneous there. -/
theorem map_mem_piece {Y : KoszulModel G Q} {l l' j : ℤ} (F : X.Chains →ₗ[A] Y.Chains)
    (h : ∀ x : X.Index, (x.1.card : ℤ) = l → F (X.chainBasis x) ∈ Y.piece l' (X.degree x))
    {f : X.Chains} (hf : f ∈ X.piece l j) : F f ∈ Y.piece l' j := by
  rw [← X.chainBasis.linearCombination_repr f, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum]
  refine Submodule.sum_mem _ fun x hx => ?_
  rw [map_smul]
  have hl : (x.1.card : ℤ) = l :=
    by_contra fun hne => Finsupp.mem_support_iff.mp hx (repr_of_mem_piece_ne hf hne)
  have ha : X.chainBasis.repr f x ∈ G (j - X.degree x) := by
    obtain ⟨I, e⟩ := x
    rw [chainBasis_repr, degree, show j - (X.deg e + ∑ t ∈ I, X.w t) =
      j - ∑ t ∈ I, X.w t - X.deg e by ring]
    exact repr_mem hG ((mem_piece.mp hf I).1 hl) e
  have := smul_piece ha (h x hl)
  rwa [sub_add_cancel] at this

omit hG

variable {Y}

/-- The Koszul complex is exact over its augmentation. -/
def Exact (X : KoszulModel G Q) : Prop :=
  ∀ f : X.Chains, X.d f = 0 → X.aug (f ∅) = 0 → ∃ g, X.d g = f

/-- The augmentation of the basis lifts to homogeneous elements. -/
def Lifts (X Y : KoszulModel G Q) : Prop :=
  ∀ e : X.B, ∃ y ∈ Y.P (X.deg e), Y.aug y = X.aug (X.basis e)

theorem empty_eq_zero {l j : ℤ} {f : X.Chains} (hf : f ∈ X.piece l j) (hl : l ≠ 0) : f ∅ = 0 :=
  (mem_piece.mp hf ∅).2 (by simpa using hl.symm)

/-- **Lifting.** There is a chain map of degree zero over the identity. -/
theorem exists_chainMap (hG : DirectSum.IsInternal G) (hY : Y.Exact) (hl : Lifts X Y) :
    ∃ F : X.Chains →ₗ[A] Y.Chains, (∀ f, F (X.d f) = Y.d (F f)) ∧
      (∀ l j f, f ∈ X.piece l j → F f ∈ Y.piece l j) ∧
      ∀ f, Y.aug (F f ∅) = X.aug (f ∅) := by
  classical
  choose y hy hy' using hl
  let S : ℕ → (X.Chains →ₗ[A] Y.Chains) → Prop := fun m F =>
    ∀ x : X.Index, x.1.card ≤ m → F (X.chainBasis x) ∈ Y.piece x.1.card (X.degree x) ∧
      Y.d (F (X.chainBasis x)) = F (X.d (X.chainBasis x)) ∧
      Y.aug (F (X.chainBasis x) ∅) = X.aug (X.chainBasis x ∅)
  have hS : ∀ m, ∃ F, S m F := by
    intro m
    induction m with
    | zero =>
      refine ⟨X.chainBasis.constr A fun x =>
        if x.1 = ∅ then Pi.single ∅ (y x.2) else 0, fun x hx => ?_⟩
      obtain ⟨I, e⟩ := x
      obtain rfl : I = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hx)
      have hmem : (Pi.single ∅ (y e) : Y.Chains) ∈ Y.piece 0 (X.degree ⟨∅, e⟩) := by
        rw [mem_piece]
        intro J
        by_cases hJ : J = ∅
        · subst hJ
          simpa [degree] using hy e
        · simp [Finset.card_eq_zero, hJ]
      have h0 : X.d (X.chainBasis ⟨∅, e⟩) = 0 :=
        d_eq_zero (j := X.degree ⟨∅, e⟩) (by simpa using chainBasis_mem (X := X) ⟨∅, e⟩)
      rw [h0, map_zero, Module.Basis.constr_basis, if_pos rfl]
      refine ⟨hmem, d_eq_zero hmem, ?_⟩
      rw [Pi.single_eq_same, chainBasis_apply, Pi.single_eq_same]
      exact hy' e
    | succ m ih =>
      obtain ⟨F, hF⟩ := ih
      have hpre : ∀ x : X.Index, x.1.card = m + 1 →
          ∃ g ∈ Y.piece x.1.card (X.degree x), Y.d g = F (X.d (X.chainBasis x)) := by
        intro x hx
        have hd : X.d (X.chainBasis x) ∈ X.piece m (X.degree x) := by
          have := d_mem (chainBasis_mem x)
          rwa [hx, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at this
        have hle : ∀ z : X.Index, (z.1.card : ℤ) = m → z.1.card ≤ m := fun z hz => by omega
        have hmem : F (X.d (X.chainBasis x)) ∈ Y.piece m (X.degree x) :=
          map_mem_piece hG F (fun z hz => hz ▸ (hF z (hle z hz)).1) hd
        have hcomm : Y.d (F (X.d (X.chainBasis x))) = 0 := by
          have := apply_eq_of_basis (Y.d ∘ₗ F) (F ∘ₗ X.d)
            (fun z hz => (hF z (hle z hz)).2.1) hd
          simpa [d_d] using this
        have haug : Y.aug (F (X.d (X.chainBasis x)) ∅) = 0 := by
          have := apply_eq_of_basis (Y.aug ∘ₗ LinearMap.proj ∅ ∘ₗ F)
            (X.aug ∘ₗ LinearMap.proj ∅) (fun z hz => (hF z (hle z hz)).2.2) hd
          simpa [aug_d_empty] using this
        obtain ⟨g, hg⟩ := hY _ hcomm haug
        obtain ⟨g', hg', hg''⟩ := exists_mem_piece_d_eq hmem hg
        exact ⟨g', by rw [hx]; push_cast; exact hg', hg''⟩
      choose g hg hg' using hpre
      refine ⟨X.chainBasis.constr A fun x =>
        if h : x.1.card = m + 1 then g x h else F (X.chainBasis x), fun x hx => ?_⟩
      have hsame : ∀ z : X.Index, z.1.card ≤ m →
          (X.chainBasis.constr A fun x =>
            if h : x.1.card = m + 1 then g x h else F (X.chainBasis x)) (X.chainBasis z) =
            F (X.chainBasis z) := fun z hz => by
        rw [Module.Basis.constr_basis, dif_neg (by omega)]
      have hd := d_mem (chainBasis_mem x)
      rw [apply_eq_of_basis _ F (fun z hz => hsame z (by omega)) hd]
      rw [Module.Basis.constr_basis]
      split_ifs with h
      · refine ⟨hg x h, hg' x h, ?_⟩
        rw [empty_eq_zero (hg x h) (by omega), empty_eq_zero (chainBasis_mem x) (by omega),
          map_zero, map_zero]
      · exact hF x (by omega)
  obtain ⟨F, hF⟩ := hS X.n
  have hle : ∀ x : X.Index, x.1.card ≤ X.n := fun x => (Finset.card_le_univ _).trans (by simp)
  refine ⟨F, fun f => ?_, fun l j f hf => ?_, fun f => ?_⟩
  · exact (LinearMap.congr_fun (X.chainBasis.ext fun x => (hF x (hle x)).2.1 :
      Y.d ∘ₗ F = F ∘ₗ X.d) f).symm
  · exact map_mem_piece hG F (fun x hx => hx ▸ (hF x (hle x)).1) hf
  · exact LinearMap.congr_fun (X.chainBasis.ext fun x => (hF x (hle x)).2.2 :
      Y.aug ∘ₗ LinearMap.proj ∅ ∘ₗ F = X.aug ∘ₗ LinearMap.proj ∅) f

/-- **Uniqueness.** A chain endomorphism of degree zero over zero is null homotopic by a homotopy
of degree zero. -/
theorem exists_homotopy (hG : DirectSum.IsInternal G) (hX : X.Exact)
    (F : X.Chains →ₗ[A] X.Chains) (hd : ∀ f, F (X.d f) = X.d (F f))
    (hmem : ∀ l j f, f ∈ X.piece l j → F f ∈ X.piece l j) (haug : ∀ f, X.aug (F f ∅) = 0) :
    ∃ H : X.Chains →ₗ[A] X.Chains, (∀ l j f, f ∈ X.piece l j → H f ∈ X.piece (l + 1) j) ∧
      ∀ f, F f = X.d (H f) + H (X.d f) := by
  classical
  let S : ℕ → (X.Chains →ₗ[A] X.Chains) → Prop := fun m H =>
    ∀ x : X.Index, x.1.card < m → H (X.chainBasis x) ∈ X.piece (x.1.card + 1) (X.degree x) ∧
      F (X.chainBasis x) = X.d (H (X.chainBasis x)) + H (X.d (X.chainBasis x))
  have hS : ∀ m, ∃ H, S m H := by
    intro m
    induction m with
    | zero => exact ⟨0, fun x hx => absurd hx (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨H, hH⟩ := ih
      have hpre : ∀ x : X.Index, x.1.card = m → ∃ g ∈ X.piece (x.1.card + 1) (X.degree x),
          X.d g = F (X.chainBasis x) - H (X.d (X.chainBasis x)) := by
        intro x hx
        have hb := chainBasis_mem x
        have hdb := d_mem hb
        have hlt : ∀ z : X.Index, (z.1.card : ℤ) = x.1.card - 1 → z.1.card < m :=
          fun z hz => by omega
        have hm1 : H (X.d (X.chainBasis x)) ∈ X.piece x.1.card (X.degree x) :=
          map_mem_piece hG H (fun z hz => by
            have := (hH z (hlt z hz)).1
            rwa [hz, sub_add_cancel] at this) hdb
        have hm : F (X.chainBasis x) - H (X.d (X.chainBasis x)) ∈
            X.piece x.1.card (X.degree x) := sub_mem (hmem _ _ _ hb) hm1
        have hcyc : X.d (F (X.chainBasis x) - H (X.d (X.chainBasis x))) = 0 := by
          have := apply_eq_of_basis F (X.d ∘ₗ H + H ∘ₗ X.d) (fun z hz => (hH z (hlt z hz)).2) hdb
          simp only [LinearMap.add_apply, LinearMap.comp_apply, d_d, map_zero, add_zero] at this
          rw [map_sub, ← this, hd, sub_self]
        have ha : X.aug ((F (X.chainBasis x) - H (X.d (X.chainBasis x))) ∅) = 0 := by
          rcases Nat.eq_zero_or_pos x.1.card with h0 | h0
          · rw [d_eq_zero (by simpa [h0] using hb), map_zero, sub_zero, haug]
          · rw [empty_eq_zero hm (by omega), map_zero]
        obtain ⟨g, hg⟩ := hX _ hcyc ha
        exact exists_mem_piece_d_eq hm hg
      choose g hg hg' using hpre
      refine ⟨X.chainBasis.constr A fun x =>
        if h : x.1.card = m then g x h else H (X.chainBasis x), fun x hx => ?_⟩
      have hd' := d_mem (chainBasis_mem x)
      rw [apply_eq_of_basis (X.chainBasis.constr A _) H (fun z hz => by
        rw [Module.Basis.constr_basis, dif_neg (by omega)]) hd']
      rw [Module.Basis.constr_basis]
      split_ifs with h
      · exact ⟨hg x h, by rw [hg' x h, sub_add_cancel]⟩
      · exact hH x (by omega)
  obtain ⟨H, hH⟩ := hS (X.n + 1)
  have hlt : ∀ x : X.Index, x.1.card < X.n + 1 := fun x =>
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))
  refine ⟨H, fun l j f hf => map_mem_piece hG H (fun x hx => hx ▸ (hH x (hlt x)).1) hf, fun f => ?_⟩
  exact LinearMap.congr_fun (X.chainBasis.ext fun x => (hH x (hlt x)).2 :
    F = X.d ∘ₗ H + H ∘ₗ X.d) f

/-- **Comparison.** Two exact Koszul models whose augmentations of bases lift both ways are
homotopy equivalent by linear maps of degree zero. -/
theorem exists_homotopyEquiv (hG : DirectSum.IsInternal G) (hX : X.Exact) (hY : Y.Exact)
    (hXY : Lifts X Y) (hYX : Lifts Y X) :
    ∃ (F : X.Chains →ₗ[A] Y.Chains) (F' : Y.Chains →ₗ[A] X.Chains)
      (H : X.Chains →ₗ[A] X.Chains) (H' : Y.Chains →ₗ[A] Y.Chains),
      (∀ f, F (X.d f) = Y.d (F f)) ∧ (∀ f, F' (Y.d f) = X.d (F' f)) ∧
      (∀ l j f, f ∈ X.piece l j → F f ∈ Y.piece l j) ∧
      (∀ l j f, f ∈ Y.piece l j → F' f ∈ X.piece l j) ∧
      (∀ l j f, f ∈ X.piece l j → H f ∈ X.piece (l + 1) j) ∧
      (∀ l j f, f ∈ Y.piece l j → H' f ∈ Y.piece (l + 1) j) ∧
      F' ∘ₗ F - LinearMap.id = X.d ∘ₗ H + H ∘ₗ X.d ∧
      F ∘ₗ F' - LinearMap.id = Y.d ∘ₗ H' + H' ∘ₗ Y.d := by
  obtain ⟨F, hF, hFm, hFa⟩ := exists_chainMap hG hY hXY
  obtain ⟨F', hF', hF'm, hF'a⟩ := exists_chainMap hG hX hYX
  obtain ⟨H, hHm, hH⟩ := exists_homotopy hG hX (F' ∘ₗ F - LinearMap.id)
    (fun f => by simp [hF, hF']) (fun l j f hf => sub_mem (hF'm _ _ _ (hFm _ _ _ hf)) hf)
    (fun f => by simp [hFa, hF'a])
  obtain ⟨H', hH'm, hH'⟩ := exists_homotopy hG hY (F ∘ₗ F' - LinearMap.id)
    (fun f => by simp [hF, hF']) (fun l j f hf => sub_mem (hFm _ _ _ (hF'm _ _ _ hf)) hf)
    (fun f => by simp [hFa, hF'a])
  exact ⟨F, F', H, H', hF, hF', hFm, hF'm, hHm, hH'm, LinearMap.ext hH, LinearMap.ext hH'⟩

end KoszulModel

end Soergel
