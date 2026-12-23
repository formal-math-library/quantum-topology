/-
The Lie algebra weight system does not change when all circles are reversed.
-/
import Canon.Lemmas.StrandChord.LieWeight.Closure
import Canon.Lemmas.ChordDiagram.Deframe
import Canon.Lemmas.StrandChord.GlueSlide
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Reversing all circles

When an automorphism `θ` of a Lie algebra keeps the form and carries the trace of every product of
operators to `-1` to the number of factors times the trace of the product in the opposite order, as
it does for the automorphism that sends a module to its dual, the weight system does not change
when all circles of a chord diagram are reversed.

* `ChordDiagram.sum_prod_functional_map_isometry`: the state sums, with any linear functionals on
  the circles, are the same for two orthonormal bases related by an isometry.
* `ChordDiagram.sum_prod_functional_reverse`: the state sum of the reversed words.
* `StrandChord.ChordAlgebra.lieWeightSystem_closures_reverse`: the weight system of a closure
  with all strands turned and all circles read backwards.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ChordDiagram

variable {m : ℕ} {K : Type*} [CommRing K] {V : Type*} [AddCommGroup V] [Module K V]
  {L : Type*} [LieRing L] [LieAlgebra K L] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A multilinear map on twice as many arguments as there are chords takes the same sum over
states on two families related by a matrix with orthonormal columns. -/
theorem sum_multilinear_eq_of_orthonormal {M : Type*} [AddCommGroup M] [Module K M]
    {α : Type*} [Fintype α] [DecidableEq α] (F : MultilinearMap K (fun _ : α × Bool => L) M)
    (g : ι → L) (A : ι → ι → K)
    (hA : ∀ j k, ∑ i, A i j * A i k = if j = k then 1 else 0) :
    (∑ σ : α → ι, F fun p => ∑ j, A (σ p.1) j • g j) = ∑ σ : α → ι, F fun p => g (σ p.1) := by
  classical
  simp only [MultilinearMap.map_sum, MultilinearMap.map_smul_univ]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have hcoef : ∀ τ : α × Bool → ι, (∑ σ : α → ι, ∏ p, A (σ p.1) (τ p)) =
      if ∀ a, τ (a, true) = τ (a, false) then 1 else 0 := by
    intro τ
    simp only [Fintype.prod_prod_type, Fintype.prod_bool]
    rw [← Fintype.prod_sum fun a i => A i (τ (a, true)) * A i (τ (a, false))]
    simp only [hA]
    by_cases h : ∀ a, τ (a, true) = τ (a, false)
    · rw [if_pos h]
      exact Finset.prod_eq_one fun a _ => if_pos (h a)
    · rw [if_neg h]
      obtain ⟨a, ha⟩ := not_forall.1 h
      exact Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha)
  simp only [hcoef, ite_smul, one_smul, zero_smul]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun σ _ => fun p : α × Bool => σ p.1) (fun σ _ => by simp)
    (fun σ _ σ' _ h => funext fun a => congrFun h (a, true)) (fun τ hτ => ?_) fun _ _ => rfl
  refine ⟨fun a => τ (a, true), Finset.mem_univ _, funext fun p => ?_⟩
  obtain ⟨a, _ | _⟩ := p
  · exact (Finset.mem_filter.1 hτ).2 a
  · rfl

/-- The states of a code give the same sum of products of linear functionals along the circles on
two families related by a matrix with orthonormal columns. -/
theorem sum_prod_functional_eq_of_orthonormal (g g' : ι → L) (A : ι → ι → K)
    (hg : ∀ i, g' i = ∑ j, A i j • g j)
    (hA : ∀ j k, ∑ i, A i j * A i k = if j = k then 1 else 0)
    (ρ : L →ₗ⁅K⁆ Module.End K V) (T : Fin m → Module.End K V →ₗ[K] K) {w : Fin m → List ℕ}
    (hw : IsCode w) :
    (∑ σ : ↥(flat w).toFinset → ι, ∏ c, T c (stateOps g' ρ w σ c).prod) =
      (∑ σ : ↥(flat w).toFinset → ι, ∏ c, T c (stateOps g ρ w σ c).prod) := by
  classical
  set s := (flat w).toFinset with hs
    -- the letter at each place
  set P := Σ c : Fin m, Fin (w c).length with hP
  have hmem : ∀ p : P, (w p.1)[p.2.val] ∈ s := fun p =>
    List.mem_toFinset.2 (mem_flat.2 ⟨p.1, List.getElem_mem _⟩)
  set e : P → s := fun p => ⟨_, hmem p⟩ with he
  have hfib : ∀ a : s, Fintype.card { p : P // e p = a } = Fintype.card Bool := by
    intro a
    rw [Fintype.card_bool, Fintype.card_subtype, ← isCode_iff_flat.1 hw a.1
      (List.mem_toFinset.1 a.2), count_flat, Finset.card_filter]
    refine (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun c _ => ?_)
    conv_rhs => rw [← List.map_getElem_finRange (w c)]
    rw [List.count, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), ← Finset.card_filter]
    congr 1
    ext i
    simp [he, Subtype.ext_iff]
  let E : P ≃ s × Bool := (Equiv.sigmaFiberEquiv e).symm.trans
    ((Equiv.sigmaCongrRight fun a => Fintype.equivOfCardEq (hfib a)).trans
      (Equiv.sigmaEquivProd _ _))
  have hE : ∀ p, (E p).1 = e p := fun p => rfl
  -- the traces along the circles as a multilinear map on the places
  obtain ⟨φ, hφ⟩ := StrandChord.exists_closureFunctional (AlgHom.id K (Module.End K V)) T
    (comp := fun p : P => p.1) (o := fun c => (List.finRange (w c).length).map (Sigma.mk c))
    (fun p c => by
      simp only [List.mem_map, List.mem_finRange, true_and]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ rfl, fun h => by subst h; exact ⟨p.2, rfl⟩⟩)
    fun c => (List.nodup_finRange _).map fun i j h => eq_of_heq (Sigma.mk.inj h).2
  set F := (φ.compLinearMap fun _ => (ρ : L →ₗ[K] Module.End K V)).domDomCongr E with hF
  have hval : ∀ (f : ι → L) (σ : s → ι),
      ∏ c, T c (stateOps f ρ w σ c).prod = F fun p => f (σ p.1) := by
    intro f σ
    rw [hF, MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply, hφ]
    refine Finset.prod_congr rfl fun c _ => congrArg _ (congrArg List.prod ?_)
    unfold stateOps
    conv_lhs => rw [← List.map_getElem_finRange (w c)]
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, hE, dif_pos (hmem ⟨c, i⟩)]
    rfl
  simp only [hval, hg]
  exact sum_multilinear_eq_of_orthonormal F g A hA

/-- An isometry carries an orthonormal basis to a family with the same sums of products of linear
functionals along the circles. -/
theorem sum_prod_functional_map_isometry (B : LinearMap.BilinForm K L) (b : Module.Basis ι K L)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (θ : L →ₗ[K] L)
    (hθ : ∀ x y, B (θ x) (θ y) = B x y) (ρ : L →ₗ⁅K⁆ Module.End K V)
    (T : Fin m → Module.End K V →ₗ[K] K) {w : Fin m → List ℕ} (hw : IsCode w) :
    (∑ σ : ↥(flat w).toFinset → ι, ∏ c, T c (stateOps (fun i => θ (b i)) ρ w σ c).prod) =
      (∑ σ : ↥(flat w).toFinset → ι, ∏ c, T c (stateOps b ρ w σ c).prod) := by
  set A : Matrix ι ι K := fun i j => b.repr (θ (b i)) j with hA
  have h1 : A * A.transpose = 1 := by
    ext i l
    have e := hθ (b i) (b l)
    rw [hb, ← b.sum_repr (θ (b i)), ← b.sum_repr (θ (b l))] at e
    simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, hb, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at e
    rw [Matrix.one_apply, ← e, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine sum_prod_functional_eq_of_orthonormal _ _ (fun i j => A i j)
    (fun i => (b.sum_repr (θ (b i))).symm) (fun j k => ?_) ρ T hw
  have h2 : A.transpose * A = 1 := mul_eq_one_comm.1 h1
  have h2 := congrFun (congrFun h2 j) k
  simpa [Matrix.mul_apply, Matrix.one_apply] using h2

/-- **The state sum of reversed words.**  When `θ` keeps the form and carries the functional of a
product on every circle to `-1` to the number of factors times the functional of the product in
the opposite order, reversing all words of a code keeps the state sum of an orthonormal basis. -/
theorem sum_prod_functional_reverse (B : LinearMap.BilinForm K L) (b : Module.Basis ι K L)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (θ : L →ₗ⁅K⁆ L)
    (hθ : ∀ x y, B (θ x) (θ y) = B x y) (ρ : L →ₗ⁅K⁆ Module.End K V)
    (T : Fin m → Module.End K V →ₗ[K] K)
    (hrev : ∀ c, ∀ l : List L, T c (l.map fun x => ρ (θ x)).prod =
      (-1) ^ l.length * T c (l.map fun x => ρ x).reverse.prod)
    {w : Fin m → List ℕ} (hw : IsCode w) :
    (∑ σ : ↥(flat (fun c => (w c).reverse)).toFinset → ι,
        ∏ c, T c (stateOps b ρ (fun c => (w c).reverse) σ c).prod) =
      (∑ σ : ↥(flat w).toFinset → ι, ∏ c, T c (stateOps b ρ w σ c).prod) := by
  classical
  have hs : (flat fun c => (w c).reverse).toFinset = (flat w).toFinset := by
    ext a
    simp [mem_flat]
  rw [← sum_prod_functional_map_isometry B b hb (θ : L →ₗ[K] L) hθ ρ T hw, hs]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hlen : Even (∑ c, (w c).length) := by
    rw [← length_flat, ← List.sum_toFinset_count_eq_length]
    rw [Finset.sum_congr rfl fun a ha => isCode_iff_flat.1 hw a (List.mem_toFinset.1 ha)]
    exact even_iff_two_dvd.2 (Finset.dvd_sum fun _ _ => dvd_rfl)
  have key : ∀ c,
      T c (stateOps (fun i => (θ : L →ₗ[K] L) (b i)) ρ w σ c).prod =
        (-1) ^ (w c).length * T c
          (stateOps b ρ (fun c => (w c).reverse) σ c).prod := by
    intro c
    have hd : ∀ f : ι → L, stateOps f ρ w σ c =
        ((w c).attach.map fun a =>
          f (σ ⟨a.1, List.mem_toFinset.2 (mem_flat.2 ⟨c, a.2⟩)⟩)).map fun x => ρ x := by
      intro f
      unfold stateOps
      rw [List.map_map]
      conv_lhs => rw [← List.attach_map_subtype_val (w c), List.map_map]
      refine List.map_congr_left fun a _ => ?_
      simp [(mem_flat.2 ⟨c, a.2⟩ : a.1 ∈ flat w)]
    have hr : stateOps b ρ (fun c => (w c).reverse) σ c = (stateOps b ρ w σ c).reverse := by
      unfold stateOps
      rw [List.map_reverse]
    have := hrev c ((w c).attach.map fun a =>
      b (σ ⟨a.1, List.mem_toFinset.2 (mem_flat.2 ⟨c, a.2⟩)⟩))
    rw [hr, hd, hd]
    simpa [List.map_map, Function.comp_def] using this
  rw [Finset.prod_congr rfl fun c _ => key c, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hlen.neg_one_pow, one_mul]

/-- A functional with state sums of linear functionals on the circles takes the same value on the
reversed words. -/
theorem apply_ofWords_reverse (B : LinearMap.BilinForm K L) (b : Module.Basis ι K L)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (θ : L →ₗ⁅K⁆ L)
    (hθ : ∀ x y, B (θ x) (θ y) = B x y) (ρ : L →ₗ⁅K⁆ Module.End K V)
    {T : Fin m → Module.End K V →ₗ[K] K}
    (hrev : ∀ c, ∀ l : List L, T c (l.map fun x => ρ (θ x)).prod =
      (-1) ^ l.length * T c (l.map fun x => ρ x).reverse.prod)
    {W : Space K m →ₗ[K] K} (hW : ∀ (w : Fin m → List ℕ) (hw : IsCode w),
      W (Space.of K (OnCircles.mk w hw)) =
        (∑ σ : ↥(flat w).toFinset → ι, ∏ c, T c (stateOps b ρ w σ c).prod))
    (w : Fin m → List ℕ) :
    W (Space.ofWords K fun c => (w c).reverse) = W (Space.ofWords K w) := by
  have hiff : IsCode (fun c => (w c).reverse) ↔ IsCode w := by
    simp [IsCode]
  by_cases hw : IsCode w
  · rw [Space.ofWords_of_isCode K hw, Space.ofWords_of_isCode K (hiff.2 hw), hW, hW,
      sum_prod_functional_reverse B b hb θ hθ ρ T hrev hw]
  · rw [Space.ofWords_of_not_isCode K hw, Space.ofWords_of_not_isCode K (mt hiff.1 hw)]

end ChordDiagram

namespace StrandChord

namespace ChordAlgebra

open ChordDiagram

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] {k n : ℕ} {V : Type*}
  [AddCommGroup V] [Module R V] {L : Type*} [LieRing L]
  [LieAlgebra R L]

/-- **Reversing all circles.**  A functional with state sums of linear functionals on the circles
that `θ` carries to the reversed products gives the closure of the strands turned upside down,
the circles read through their strands in the opposite order, the value of the closure. -/
theorem apply_closures_reverse (B : LinearMap.BilinForm R L)
    (b : Module.Basis (Fin n) R L) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (θ : L →ₗ⁅R⁆ L) (hθ : ∀ x y, B (θ x) (θ y) = B x y) (ρ : L →ₗ⁅R⁆ Module.End R V)
    {T : Fin k → Module.End R V →ₗ[R] R}
    (hrev : ∀ c, ∀ l : List L, T c (l.map fun x => ρ (θ x)).prod =
      (-1) ^ l.length * T c (l.map fun x => ρ x).reverse.prod)
    {W : Space R k →ₗ[R] R} (hW : ∀ (w : Fin k → List ℕ) (hw : IsCode w),
      W (Space.of R (OnCircles.mk w hw)) =
        ∑ σ : ↥(flat w).toFinset → Fin n, ∏ c, T c (stateOps b ρ w σ c).prod)
    {comp : ι → Fin k} {o : Fin k → List ι} (ho : ∀ s i, s ∈ o i ↔ comp s = i)
    (hnd : ∀ i, (o i).Nodup) (X : ChordAlgebra R ι) :
    W (closures R comp (fun i => (o i).reverse) (glue R (fun a => (a, 0)) (fun _ => true) X)) =
      W (closures R comp o X) := by
  refine DFunLike.congr_fun (LinearMap.ext_on_range (span_range_of R)
    (f := W ∘ₗ (closures R comp fun i => (o i).reverse) ∘ₗ
      glue R (fun a => (a, 0)) (fun _ => true))
    (g := W ∘ₗ closures R comp o) fun D => ?_) X
  have hp : Function.Injective (fun s : ι => (s, 0)) := fun _ _ h => (Prod.mk.inj h).1
  have ho' : ∀ s i, s ∈ (o i).reverse ↔ comp s = i := fun s i => List.mem_reverse.trans (ho s i)
  simp only [LinearMap.comp_apply]
  rw [glue_of R hp, show D.glueSign (fun _ => true) = 1 from
      (D.glueSign_not fun _ => false).trans (Diagram.glueSign_eq_one fun _ _ => rfl),
    one_smul, closures_of R fun s => (ho' s _).mpr rfl, closures_of R fun s => (ho s _).mpr rfl]
  set P := (Raw.points D.chords).image (chordsAt D.chords) with hP
  have ha : ∀ x ∈ chordPoints D.chords, ∀ y ∈ chordPoints D.chords,
      P.toList.idxOf (chordsAt D.chords x) = P.toList.idxOf (chordsAt D.chords y) →
        chordsAt D.chords x = chordsAt D.chords y := fun x hx y _ h =>
    (List.idxOf_inj (Finset.mem_toList.2 (Finset.mem_image_of_mem _ hx))).1 h
  have hD : D.glue (fun s => (s, 0)) (fun _ => false) = D := by
    rw [Diagram.glue_self_eq_ofRaw]
    conv_rhs => rw [← Diagram.ofRaw_chords D]
    congr 1
    simp
  conv_rhs => rw [← hD, Diagram.closuresClass_glue_turn R ho hnd (fun _ => false) D P.toList.idxOf ha]
  rw [Diagram.closuresClass_glue_turn R ho' (fun i => List.nodup_reverse.2 (hnd i)) _ D P.toList.idxOf ha,
    ← apply_ofWords_reverse B b hb θ hθ ρ hrev hW]
  congr 2
  funext i
  simp [List.reverse_flatten, List.map_reverse, List.flatMap_def, List.map_map,
    Function.comp_def]

/-- **Reversing all circles keeps the weight system.**  The closure of the strands turned upside
down, the circles read through their strands in the opposite order, has the weight of the
closure. -/
theorem lieWeightSystem_closures_reverse (B : LinearMap.BilinForm R L) (hB : B.lieInvariant L)
    (b : Module.Basis (Fin n) R L) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (θ : L →ₗ⁅R⁆ L) (hθ : ∀ x y, B (θ x) (θ y) = B x y) (ρ : L →ₗ⁅R⁆ Module.End R V)
    (hrev : ∀ l : List L, LinearMap.trace R V (l.map fun x => ρ (θ x)).prod =
      (-1) ^ l.length * LinearMap.trace R V (l.map fun x => ρ x).reverse.prod)
    {comp : ι → Fin k} {o : Fin k → List ι} (ho : ∀ s i, s ∈ o i ↔ comp s = i)
    (hnd : ∀ i, (o i).Nodup) (X : ChordAlgebra R ι) :
    lieWeightSystem B hB b hb ρ k (closures R comp (fun i => (o i).reverse)
        (glue R (fun a => (a, 0)) (fun _ => true) X)) =
      lieWeightSystem B hB b hb ρ k (closures R comp o X) :=
  apply_closures_reverse B b hb θ hθ ρ (T := fun _ => LinearMap.trace R V) (fun _ => hrev)
    (fun _ hw => lieWeightSystem_of_code B hB b hb ρ hw) ho hnd X

end ChordAlgebra

end StrandChord

end
