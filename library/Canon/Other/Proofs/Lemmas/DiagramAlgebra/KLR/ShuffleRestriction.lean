import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.RestrictionAdjunction
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.ShuffleIndependence
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.ShuffleSpanning

/-!
# Every projective module of a KLR algebra has a restriction

Over a field `1_{ν,ν'} R(ν + ν') e(s)` is the projective `R(ν) ⊗ R(ν')`-module of the shuffles of
`s`, as the words of shuffles span it freely up to the idempotents of their colours. Hence the
restriction of any projective is the summand of such modules cut out by the lifted idempotent.

## Main statements

* `Canon.KLR.isRestriction_shuffleModule`: the restriction of `R(ν + ν') e(s)`.
* `Canon.KLR.exists_isRestriction`: every projective has a restriction.
-/

noncomputable section

namespace Canon.KLR

universe u v

open Matrix

open scoped TensorProduct

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  {ν ν' : I →₀ ℕ}

/-- The combination over juxtapositions of the words of the shuffles of `s`. -/
def shuffleMap (s : Seq (ν + ν')) :
    (Shuffle ν ν' s → KLRAlgebra P ν ⊗[k] KLRAlgebra P ν') →ₗ[k] KLRAlgebra P (ν + ν') where
  toFun c := ∑ f, juxtapose P ν ν' (c f) *
    (crossingWord P (ν + ν') (shuffleLetters 0 f.1) * e P s)
  map_add' c c' := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a c := by simp [Finset.smul_sum]

lemma shuffleMap_apply (s : Seq (ν + ν')) (c : Shuffle ν ν' s → _) :
    shuffleMap P s c = ∑ f, juxtapose P ν ν' (c f) *
      (crossingWord P (ν + ν') (shuffleLetters 0 f.1) * e P s) := rfl

lemma concatUnit_mul_shuffleMap (s : Seq (ν + ν')) (c : Shuffle ν ν' s → _) :
    concatUnit P ν ν' * shuffleMap P s c = shuffleMap P s c := by
  rw [shuffleMap_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by rw [← mul_assoc, concatUnit_mul_juxtapose]

open scoped Classical in
lemma shuffleMap_mul_e (s t : Seq (ν + ν')) (c : Shuffle ν ν' s → _) :
    shuffleMap P s c * e P t = if s = t then shuffleMap P s c else 0 := by
  rw [shuffleMap_apply, Finset.sum_mul]
  split_ifs with h
  · exact Finset.sum_congr rfl fun f _ => by rw [← h, mul_assoc, mul_assoc, e_mul_self]
  · exact Finset.sum_eq_zero fun f _ => by
      rw [mul_assoc, mul_assoc, e_mul_of_ne P h, mul_zero, mul_zero]

lemma shuffleMap_smul (s : Seq (ν + ν')) (t : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν')
    (c : Shuffle ν ν' s → _) :
    shuffleMap P s (t • c) = juxtapose P ν ν' t * shuffleMap P s c := by
  rw [shuffleMap_apply, shuffleMap_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

/-- The coefficients that are fixed by the idempotents of their colours. -/
def IsShuffleCoeff (s : Seq (ν + ν'))
    (c : Shuffle ν ν' s → KLRAlgebra P ν ⊗[k] KLRAlgebra P ν') : Prop :=
  ∀ f, c f * e P f.leftSeq ⊗ₜ e P f.rightSeq = c f

lemma shuffleMap_injective {s : Seq (ν + ν')} {c c' : Shuffle ν ν' s → _}
    (hc : IsShuffleCoeff P s c) (hc' : IsShuffleCoeff P s c')
    (h : shuffleMap P s c = shuffleMap P s c') : c = c' := by
  have e0 := eq_zero_of_sum_shuffle_eq_zero P s (c - c') (by
    rw [← sub_eq_zero.2 h, ← map_sub, shuffleMap_apply]
    exact Finset.sum_congr rfl fun f _ => by rw [Pi.sub_apply, sub_mul, hc f, hc' f])
  funext f
  have := e0 f
  rwa [Pi.sub_apply, sub_mul, hc f, hc' f, sub_eq_zero] at this

lemma exists_shuffleMap_eq (s : Seq (ν + ν')) (r : KLRAlgebra P (ν + ν')) :
    ∃ c, IsShuffleCoeff P s c ∧ shuffleMap P s c = concatUnit P ν ν' * r * e P s := by
  obtain ⟨c, hc⟩ := exists_shuffle_sum (P := P) s r
  refine ⟨fun f => c f * e P f.leftSeq ⊗ₜ e P f.rightSeq, fun f => ?_, hc.symm⟩
  rw [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, e_mul_self, e_mul_self]

lemma crossingWord_shuffle_mul_e_mem {s : Seq (ν + ν')} (f : Shuffle ν ν' s) :
    crossingWord P (ν + ν') (shuffleLetters 0 f.1) * e P s ∈
      degreePiece P (ν + ν') (shuffleDegree D f.1 s.1) :=
  (crossingWord_shuffleLetters_mem_degreePiece P f.1 s.1 [] s f.length_eq rfl).2

lemma shuffleMap_mem_degreePiece {s : Seq (ν + ν')} {n : ℤ} {c : Shuffle ν ν' s → _}
    (h : ∀ f, c f ∈ tensorDegreePiece P ν ν' (n - shuffleDegree D f.1 s.1)) :
    shuffleMap P s c ∈ degreePiece P (ν + ν') n :=
  sum_mem fun f _ => by
    have := SetLike.GradedMul.mul_mem (GradedProjective.map_mem_of_mem_tensorPiece _
        (juxtapose_mem_degreePiece P _ _) (h f))
      (crossingWord_shuffle_mul_e_mem P f)
    rwa [sub_add_cancel] at this

/-- Each tensor has a component of each degree, which gives that of its juxtapositions. -/
lemma exists_component (z : KLRAlgebra P ν ⊗[k] KLRAlgebra P ν') :
    ∀ j, ∃ zj ∈ tensorDegreePiece P ν ν' j, ∀ (w : KLRAlgebra P (ν + ν')) (δ : ℤ),
      w ∈ degreePiece P (ν + ν') δ →
        (degreeMap P (ν + ν') (juxtapose P ν ν' z * w)).coeff (j + δ) =
          juxtapose P ν ν' zj * w := by
  classical
  induction z using TensorProduct.induction_on with
  | zero => exact fun j => ⟨0, zero_mem _, fun w δ _ => by simp⟩
  | add y z hy hz =>
    intro j
    obtain ⟨⟨yj, hyj, hy⟩, ⟨zj, hzj, hz⟩⟩ := And.intro (hy j) (hz j)
    exact ⟨yj + zj, add_mem hyj hzj, fun w δ hw => by
      rw [map_add (juxtapose P ν ν'), map_add (juxtapose P ν ν'), add_mul, add_mul,
        map_add (degreeMap P (ν + ν')),
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hy w δ hw, hz w δ hw]⟩
  | tmul a b =>
    have ha : a ∈ ⨆ p, degreePiece P ν p := by simp [iSup_degreePiece]
    refine Submodule.iSup_induction _ (motive := fun a => ∀ j, ∃ zj ∈ tensorDegreePiece P ν ν' j,
      ∀ (w : KLRAlgebra P (ν + ν')) (δ : ℤ), w ∈ degreePiece P (ν + ν') δ →
        (degreeMap P (ν + ν') (juxtapose P ν ν' (a ⊗ₜ b) * w)).coeff (j + δ) =
          juxtapose P ν ν' zj * w) ha (fun p a ha => ?_) (fun j => ⟨0, zero_mem _, by simp⟩)
      fun a a' h h' j => ?_
    swap
    · obtain ⟨⟨yj, hyj, hy⟩, ⟨zj, hzj, hz⟩⟩ := And.intro (h j) (h' j)
      exact ⟨yj + zj, add_mem hyj hzj, fun w δ hw => by
        rw [TensorProduct.add_tmul, map_add (juxtapose P ν ν'), map_add (juxtapose P ν ν'),
          add_mul, add_mul, map_add (degreeMap P (ν + ν')),
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hy w δ hw,
          hz w δ hw]⟩
    have hb : b ∈ ⨆ q, degreePiece P ν' q := by simp [iSup_degreePiece]
    refine Submodule.iSup_induction _ (motive := fun b => ∀ j, ∃ zj ∈ tensorDegreePiece P ν ν' j,
      ∀ (w : KLRAlgebra P (ν + ν')) (δ : ℤ), w ∈ degreePiece P (ν + ν') δ →
        (degreeMap P (ν + ν') (juxtapose P ν ν' (a ⊗ₜ b) * w)).coeff (j + δ) =
          juxtapose P ν ν' zj * w) hb (fun q b hb j => ?_) (fun j => ⟨0, zero_mem _, by simp⟩)
      fun b b' h h' j => ?_
    swap
    · obtain ⟨⟨yj, hyj, hy⟩, ⟨zj, hzj, hz⟩⟩ := And.intro (h j) (h' j)
      exact ⟨yj + zj, add_mem hyj hzj, fun w δ hw => by
        rw [TensorProduct.tmul_add, map_add (juxtapose P ν ν'), map_add (juxtapose P ν ν'),
          add_mul, add_mul, map_add (degreeMap P (ν + ν')),
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hy w δ hw,
          hz w δ hw]⟩
    refine ⟨if p + q = j then a ⊗ₜ b else 0, ?_, fun w δ hw => ?_⟩
    · split_ifs with hpq
      · exact hpq ▸ tmul_mem_tensorPiece ha hb
      · exact zero_mem _
    · rw [(mem_degreePiece P _).1
        (SetLike.GradedMul.mul_mem (juxtapose_mem_degreePiece P ν ν' ha hb) hw),
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      rcases eq_or_ne (p + q) j with hpq | hpq
      · rw [if_pos hpq, if_pos (by rw [hpq])]
      · rw [if_neg hpq, if_neg (fun e => hpq (add_right_cancel e)), map_zero, zero_mul]

/-- The coefficients of a homogeneous combination of shuffles are homogeneous. -/
lemma mem_tensorDegreePiece_of_shuffleMap {s : Seq (ν + ν')} {n : ℤ} {c : Shuffle ν ν' s → _}
    (hc : IsShuffleCoeff P s c) (h : shuffleMap P s c ∈ degreePiece P (ν + ν') n)
    (f : Shuffle ν ν' s) : c f ∈ tensorDegreePiece P ν ν' (n - shuffleDegree D f.1 s.1) := by
  classical
  choose cj hcj hcoeff using fun g : Shuffle ν ν' s =>
    exists_component P (c g) (n - shuffleDegree D g.1 s.1)
  let c' : Shuffle ν ν' s → KLRAlgebra P ν ⊗[k] KLRAlgebra P ν' :=
    fun g => cj g * e P g.leftSeq ⊗ₜ e P g.rightSeq
  have hc' : ∀ g, c' g ∈ tensorDegreePiece P ν ν' (n - shuffleDegree D g.1 s.1) := fun g => by
    have := SetLike.GradedMul.mul_mem (hcj g)
      (tmul_mem_tensorPiece (e_mem_degreePiece P g.leftSeq) (e_mem_degreePiece P g.rightSeq))
    simpa using this
  have htop : ∀ g : Shuffle ν ν' s, e P (g.leftSeq.append g.rightSeq) *
      (crossingWord P (ν + ν') (shuffleLetters 0 g.1) * e P s) =
        crossingWord P (ν + ν') (shuffleLetters 0 g.1) * e P s := fun g => by
    rw [show g.leftSeq.append g.rightSeq = wordSeq (shuffleLetters 0 g.1) s from Seq.ext (by
      have := (crossingWord_shuffleLetters_mem_degreePiece P g.1 s.1 [] s g.length_eq rfl).1
      simpa [Shuffle.leftSeq, Shuffle.rightSeq] using this.symm),
      crossingWord_mul_e, ← mul_assoc, e_mul_self]
  have hfix : IsShuffleCoeff P s c' := fun g => by
    show cj g * _ * _ = cj g * _
    rw [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, e_mul_self, e_mul_self]
  have e0 : shuffleMap P s c' = shuffleMap P s c := by
    have h1 := (mem_degreePiece P _).1 h
    have h2 : shuffleMap P s c = (degreeMap P (ν + ν') (shuffleMap P s c)).coeff n := by
      rw [h1, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    rw [h2, shuffleMap_apply P s c, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      shuffleMap_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [show n = n - shuffleDegree D g.1 s.1 + shuffleDegree D g.1 s.1 by ring,
      hcoeff g _ _ (crossingWord_shuffle_mul_e_mem P g)]
    show juxtapose P ν ν' (cj g * _) * _ = _
    rw [map_mul, juxtapose_e, mul_assoc, htop]
  rw [← shuffleMap_injective P hfix hc e0]
  exact hc' f

/-- The restriction of `R(ν + ν') e(s)` is the module of the shuffles of `s`. -/
theorem isRestriction_shuffleModule (a : ℤ) (s : Seq (ν + ν')) :
    IsRestriction (GradedProjective.ofIdempotent a (e P s) (e_mem_degreePiece P s)
      (e_mul_self P s)) (shuffleModule P a s) := by
  classical
  set M : Proj P (ν + ν') := GradedProjective.ofIdempotent a (e P s) (e_mem_degreePiece P s)
    (e_mul_self P s) with hM
  set N := shuffleModule P a s with hN
  have hrow : ∀ c : Shuffle ν ν' s → KLRAlgebra P ν ⊗[k] KLRAlgebra P ν',
      c ∈ N.rowModule ↔ IsShuffleCoeff P s c := fun c => by
    show c ᵥ* Matrix.diagonal _ = c ↔ _
    rw [funext_iff]
    simp [IsShuffleCoeff, vecMul_diagonal]
  have hmem : ∀ c, (fun _ : Unit => shuffleMap P s c) ∈ restrictionModule M := fun c => by
    refine mem_restrictionModule.2 ⟨funext fun u => ?_, fun _ => concatUnit_mul_shuffleMap P s c⟩
    show ∑ _ : Unit, shuffleMap P s c * e P s = shuffleMap P s c
    rw [Fintype.sum_unique, shuffleMap_mul_e, if_pos rfl]
  let g : N.rowModule.restrictScalars k →ₗ[k] restrictionModule M :=
    { toFun := fun c => ⟨fun _ => shuffleMap P s c.1, hmem c.1⟩
      map_add' := fun c c' => Subtype.ext (funext fun _ => map_add (shuffleMap P s) c.1 c'.1)
      map_smul' := fun b c => Subtype.ext (funext fun _ => map_smul (shuffleMap P s) b c.1) }
  have hg : Function.Bijective g := by
    refine ⟨fun c c' h => Subtype.ext (shuffleMap_injective P ((hrow _).1 c.2) ((hrow _).1 c'.2)
      (congrFun (congrArg Subtype.val h) ())), fun v => ?_⟩
    obtain ⟨c, hc, he⟩ := exists_shuffleMap_eq P s (v.1 ())
    refine ⟨⟨c, (hrow c).2 hc⟩, Subtype.ext (funext fun u => ?_)⟩
    obtain ⟨h1, h2⟩ := mem_restrictionModule.1 v.2
    show shuffleMap P s c = v.1 ()
    have h3 : ∑ _ : Unit, v.1 () * e P s = v.1 () := congrFun h1 ()
    rw [Fintype.sum_unique] at h3
    refine he.trans (Eq.trans ?_ h3)
    exact congrArg (· * e P s) (h2 ())
  refine ⟨(LinearEquiv.ofBijective g hg).symm, fun v n => ?_, fun t v w hw => ?_⟩
  · obtain ⟨c, rfl⟩ := hg.2 v
    rw [show g c = LinearEquiv.ofBijective g hg c from rfl, LinearEquiv.symm_apply_apply]
    refine ⟨fun h f _ => ?_, fun h _ _ => ?_⟩
    · have hs : shuffleMap P s c.1 ∈ degreePiece P (ν + ν') (n - a) := h () trivial
      have := mem_tensorDegreePiece_of_shuffleMap P ((hrow _).1 c.2) hs f
      rwa [sub_sub] at this
    · refine shuffleMap_mem_degreePiece P fun f => ?_
      rw [show n - M.deg _ - shuffleDegree D f.1 s.1 = n - (a + shuffleDegree D f.1 s.1) from
        sub_sub ..]
      exact h f trivial
  · obtain ⟨c, rfl⟩ := hg.2 v
    rw [show g c = LinearEquiv.ofBijective g hg c from rfl, LinearEquiv.symm_apply_apply]
    have : w = g (⟨t • c.1, N.rowModule.smul_mem t c.2⟩ : N.rowModule.restrictScalars k) :=
      Subtype.ext (hw.trans (funext fun _ => (shuffleMap_smul P s t c.1).symm))
    rw [this, show g _ = LinearEquiv.ofBijective g hg _ from rfl, LinearEquiv.symm_apply_apply]

/-- Every finitely generated graded projective `R(ν + ν')`-module has a restriction. -/
theorem exists_isRestriction (ν ν' : I →₀ ℕ) (M : Proj P (ν + ν')) :
    ∃ N, IsRestriction M N := by
  classical
  let enum := (Fintype.equivFin (Seq (ν + ν'))).symm
  let ι := Σ l : M.index × Fin (Fintype.card (Seq (ν + ν'))), Shuffle ν ν' (enum l.2)
  let T := KLRAlgebra P ν ⊗[k] KLRAlgebra P ν'
  let Φ : (ι → T) →ₗ[k] M.index → KLRAlgebra P (ν + ν') :=
    LinearMap.pi fun j => ∑ q, shuffleMap P (enum q) ∘ₗ
      LinearMap.pi fun f => LinearMap.proj (⟨(j, q), f⟩ : ι)
  have hΦ : ∀ c j, Φ c j = ∑ q, shuffleMap P (enum q) fun f => c ⟨(j, q), f⟩ := fun c j => by
    simp [Φ]
    rfl
  have hΦe : ∀ c j q, Φ c j * e P (enum q) = shuffleMap P (enum q) fun f => c ⟨(j, q), f⟩ :=
    fun c j q => by
      rw [hΦ, Finset.sum_mul, Finset.sum_eq_single q]
      · rw [shuffleMap_mul_e, if_pos rfl]
      · intro q' _ hq
        rw [shuffleMap_mul_e, if_neg fun e => hq (enum.injective e)]
      · simp
  have hΦU : ∀ c j, concatUnit P ν ν' * Φ c j = Φ c j := fun c j => by
    rw [hΦ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => concatUnit_mul_shuffleMap P _ _
  have hΦsmul : ∀ (t : T) c, Φ (t • c) = juxtapose P ν ν' t • Φ c := fun t c => funext fun j => by
    rw [Pi.smul_apply, smul_eq_mul, hΦ, hΦ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => shuffleMap_smul P _ t _
  let Good : (ι → T) → Prop := fun c =>
    ∀ j q, IsShuffleCoeff P (enum q) fun f => c ⟨(j, q), f⟩
  have hinj : ∀ c c', Good c → Good c' → Φ c = Φ c' → c = c' := fun c c' hc hc' h => by
    funext ⟨⟨j, q⟩, f⟩
    exact congrFun (shuffleMap_injective P (hc j q) (hc' j q)
      (by rw [← hΦe, ← hΦe, h])) f
  have hsurj : ∀ v : M.index → KLRAlgebra P (ν + ν'),
      ∃ c, Good c ∧ ∀ j, Φ c j = concatUnit P ν ν' * v j := fun v => by
    choose c hc he using fun j q => exists_shuffleMap_eq (ν := ν) (ν' := ν') P (enum q) (v j)
    refine ⟨fun x => c x.1.1 x.1.2 x.2, hc, fun j => ?_⟩
    rw [hΦ, ← mul_one (concatUnit P ν ν' * v j), ← sum_e P, ← enum.sum_comp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => he j q
  let deg : ι → ℤ := fun x => M.deg x.1.1 + shuffleDegree D x.2.1 (enum x.1.2).1
  have hdegree : ∀ c, Good c → ∀ n, (∀ x, c x ∈ tensorDegreePiece P ν ν' (n - deg x)) ↔
      ∀ j, Φ c j ∈ degreePiece P (ν + ν') (n - M.deg j) := fun c hc n => by
    refine ⟨fun h j => ?_, fun h ⟨⟨j, q⟩, f⟩ => ?_⟩
    · rw [hΦ]
      exact sum_mem fun q _ => shuffleMap_mem_degreePiece P fun f => by
        rw [sub_sub]
        exact h ⟨(j, q), f⟩
    · have hm := SetLike.GradedMul.mul_mem (h j) (e_mem_degreePiece P (enum q))
      rw [hΦe, add_zero] at hm
      have := mem_tensorDegreePiece_of_shuffleMap P (hc j q) hm f
      rwa [sub_sub] at this
  -- the rows of the lifted idempotent
  let row : ι → M.index → KLRAlgebra P (ν + ν') := fun x j =>
    juxtapose P ν ν' (e P x.2.leftSeq ⊗ₜ e P x.2.rightSeq) *
      (crossingWord P (ν + ν') (shuffleLetters 0 x.2.1) * e P (enum x.1.2) * M.idem x.1.1 j)
  choose E hEgood hE using fun x => hsurj (row x)
  have hErow : ∀ x j, Φ (E x) j = row x j := fun x j => by
    rw [hE, show row x j = _ from rfl, ← mul_assoc, concatUnit_mul_juxtapose]
  -- coordinates times the lifted idempotent
  have hmulE : ∀ c : ι → T, Good (c ᵥ* Matrix.of E) ∧
      (Good c → Φ (c ᵥ* Matrix.of E) = Φ c ᵥ* M.idem) := fun c => by
    have hc' : c ᵥ* Matrix.of E = ∑ x, c x • E x := funext fun y => by
      simp [vecMul, dotProduct, Finset.sum_apply]
    refine ⟨fun j q f => ?_, fun hc => funext fun j => ?_⟩
    · show (c ᵥ* Matrix.of E) ⟨(j, q), f⟩ * _ = (c ᵥ* Matrix.of E) ⟨(j, q), f⟩
      rw [hc', Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by
        rw [Pi.smul_apply, smul_eq_mul, mul_assoc, hEgood x j q f]
    · rw [hc', map_sum, Finset.sum_apply]
      simp only [hΦsmul, Pi.smul_apply, smul_eq_mul, hErow]
      simp only [vecMul, dotProduct, hΦ, Finset.sum_mul, shuffleMap_apply]
      rw [Fintype.sum_sigma, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun f _ => ?_
      show juxtapose P ν ν' (c ⟨(i, q), f⟩) * (juxtapose P ν ν'
        (e P f.leftSeq ⊗ₜ e P f.rightSeq) * _) = _
      rw [← mul_assoc, ← map_mul, hc i q f]
      simp only [mul_assoc]
  have hidem : Matrix.of E * Matrix.of E = Matrix.of E := funext fun x => by
    refine hinj _ _ (hmulE (E x)).1 (hEgood x) (((hmulE (E x)).2 (hEgood x)).trans ?_)
    refine funext fun j => ?_
    show (∑ i, Φ (E x) i * M.idem i j) = Φ (E x) j
    simp only [hErow, row, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Matrix.mul_apply,
      M.idem_mul_idem]
  have hEdeg : ∀ x y, Matrix.of E x y ∈ tensorDegreePiece P ν ν' (deg x - deg y) := fun x y =>
    (hdegree _ (hEgood x) (deg x)).2 (fun j => by
      rw [hErow]
      have := SetLike.GradedMul.mul_mem (juxtapose_mem_degreePiece P ν ν'
        (e_mem_degreePiece P x.2.leftSeq) (e_mem_degreePiece P x.2.rightSeq))
        (SetLike.GradedMul.mul_mem (crossingWord_shuffle_mul_e_mem P x.2) (M.idem_mem x.1.1 j))
      convert this using 2
      simp only [deg]
      ring) y
  let N : GradedProjective (tensorDegreePiece P ν ν') :=
    { index := ι, deg := deg, idem := Matrix.of E, idem_mem := hEdeg, idem_mul_idem := hidem }
  have hgood : ∀ c ∈ N.rowModule, Good c := fun c hc => by
    rw [← show c ᵥ* Matrix.of E = c from hc]
    exact (hmulE c).1
  have hmem : ∀ c ∈ N.rowModule, Φ c ∈ restrictionModule M := fun c hc =>
    mem_restrictionModule.2 ⟨((hmulE c).2 (hgood c hc)).symm.trans (congrArg Φ hc), hΦU c⟩
  let g : N.rowModule.restrictScalars k →ₗ[k] restrictionModule M :=
    { toFun := fun c => ⟨Φ c.1, hmem c.1 c.2⟩
      map_add' := fun c c' => Subtype.ext (map_add Φ c.1 c'.1)
      map_smul' := fun b c => Subtype.ext (map_smul Φ b c.1) }
  have hg : Function.Bijective g := by
    refine ⟨fun c c' h => Subtype.ext (hinj _ _ (hgood _ c.2) (hgood _ c'.2)
      (congrArg Subtype.val h)), fun v => ?_⟩
    obtain ⟨h1, h2⟩ := mem_restrictionModule.1 v.2
    obtain ⟨c, hc, he⟩ := hsurj v.1
    have hv : Φ c = v.1 := funext fun j => (he j).trans (h2 j)
    have hfix : c ᵥ* Matrix.of E = c :=
      hinj _ _ (hmulE c).1 hc (((hmulE c).2 hc).trans (by rw [hv]; exact h1))
    exact ⟨⟨c, hfix⟩, Subtype.ext hv⟩
  refine ⟨N, (LinearEquiv.ofBijective g hg).symm, fun v n => ?_, fun t v w hw => ?_⟩
  · obtain ⟨c, rfl⟩ := hg.2 v
    rw [show g c = LinearEquiv.ofBijective g hg c from rfl, LinearEquiv.symm_apply_apply]
    exact ⟨fun h x _ => (hdegree _ (hgood _ c.2) n).2 (fun j => h j trivial) x,
      fun h j _ => (hdegree _ (hgood _ c.2) n).1 (fun x => h x trivial) j⟩
  · obtain ⟨c, rfl⟩ := hg.2 v
    rw [show g c = LinearEquiv.ofBijective g hg c from rfl, LinearEquiv.symm_apply_apply]
    have : w = g (⟨t • c.1, N.rowModule.smul_mem t c.2⟩ : N.rowModule.restrictScalars k) :=
      Subtype.ext (hw.trans (hΦsmul t c.1).symm)
    rw [this, show g _ = LinearEquiv.ofBijective g hg _ from rfl, LinearEquiv.symm_apply_apply]

end Canon.KLR

end
