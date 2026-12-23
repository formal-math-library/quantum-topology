/-
The algebra map from chord diagrams on strands given by an invariant family in an algebra.
-/
import Canon.Lemmas.StrandChord.LieWeight.StateSum
import Canon.Lemmas.StrandChord.RawFourTerm
import Canon.Lemmas.StrandChord.Chords

/-!
# The weight of chord diagrams for an invariant family

For an invariant family `x` of an algebra `A` (`Raw.IsInvariantFamily`), as an orthonormal basis
of a Lie algebra in its enveloping algebra or in its endomorphisms of a representation, the state
sum of a chord diagram on the strands `ι` gives an algebra map
`ChordAlgebra.lieWeight : ChordAlgebra R ι →ₐ[R] ⨂[R] _ : ι, A`: a chord goes to the sum over `a`
of `x a` placed at both its ends, and the first factor of a product is the upper diagram.
-/

open scoped TensorProduct

noncomputable section

namespace StrandChord

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]
  {n : ℕ}

namespace Raw

/-- The two ends of the chords of a set of chords, in some order. -/
def setEnd (S : Finset (Sym2 (ι × ℕ))) (p : S × Bool) : ι × ℕ :=
  if p.2 then (Quot.out p.1.1).2 else (Quot.out p.1.1).1

omit [DecidableEq ι] in
/-- The chord of the two ends is the chord. -/
theorem mk_setEnd (S : Finset (Sym2 (ι × ℕ))) (a : S) :
    s(setEnd S (a, false), setEnd S (a, true)) = a.1 :=
  Quot.out_eq a.1

omit [DecidableEq ι] in
/-- An end of a chord lies on it. -/
theorem setEnd_mem (S : Finset (Sym2 (ι × ℕ))) (p : S × Bool) : setEnd S p ∈ p.1.1 := by
  obtain ⟨a, c⟩ := p
  conv => arg 1; rw [← mk_setEnd S a]
  cases c
  · exact Sym2.mem_mk_left _ _
  · exact Sym2.mem_mk_right _ _

/-- The ends of the chords of a valid set are distinct. -/
theorem setEnd_injective {S : Finset (Sym2 (ι × ℕ))} (hS : IsValid S) :
    Function.Injective (setEnd S) := by
  rintro ⟨a, c⟩ ⟨b, d⟩ h
  obtain rfl : a = b := Subtype.ext (hS.eq_of_mem a.2 b.2 (setEnd_mem S (a, c))
    (h ▸ setEnd_mem S (b, d)))
  have hne : setEnd S (a, false) ≠ setEnd S (a, true) := fun e =>
    hS.1 _ a.2 (by rw [← mk_setEnd S a, Sym2.mk_isDiag_iff]; exact e)
  cases c <;> cases d <;> first | rfl | exact absurd h hne | exact absurd h.symm hne

omit [DecidableEq ι] in
/-- The chords of the ends are the chords of the set. -/
theorem range_setEnd (S : Finset (Sym2 (ι × ℕ))) :
    (Set.range fun a => s(setEnd S (a, false), setEnd S (a, true))) =
      (S : Set (Sym2 (ι × ℕ))) := by
  simp only [mk_setEnd]
  ext c
  simp

/-- The ends of a set of chords are its points. -/
theorem setEnd_mem_points (S : Finset (Sym2 (ι × ℕ))) (p : S × Bool) :
    setEnd S p ∈ points S :=
  mem_points.mpr ⟨_, p.1.2, setEnd_mem S p⟩

variable {α : Type*} [Fintype α]

/-- Chords given by distinct ends form a valid set. -/
theorem isValid_image_pair {e : α × Bool → ι × ℕ} (he : Function.Injective e) :
    IsValid (Finset.univ.image fun a => s(e (a, false), e (a, true))) := by
  constructor
  · intro c hc
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hc
    rw [Sym2.mk_isDiag_iff]
    exact fun h => Bool.false_ne_true (Prod.mk.inj (he h)).2
  · intro c hc c' hc' hne
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hc'
    rw [Finset.disjoint_left]
    intro z hz hz'
    rw [Sym2.mem_toFinset, Sym2.mem_iff] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with h | h <;>
      exact hne (by rw [(Prod.mk.inj (he h)).1])

/-- The points of chords given by distinct ends are the ends. -/
theorem points_image_pair (e : α × Bool → ι × ℕ) :
    points (Finset.univ.image fun a => s(e (a, false), e (a, true))) = Finset.univ.image e := by
  ext z
  simp only [mem_points, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and,
    Sym2.mem_iff]
  constructor
  · rintro ⟨a, rfl | rfl⟩ <;> exact ⟨_, rfl⟩
  · rintro ⟨⟨a, c⟩, rfl⟩
    cases c
    · exact ⟨a, Or.inl rfl⟩
    · exact ⟨a, Or.inr rfl⟩

end Raw

namespace Diagram

open Raw

variable (R) in
/-- The state sum of a diagram for the labels `x`. -/
def lieValue (x : Fin n → A) (D : Diagram ι) : ⨂[R] _ : ι, A :=
  stateSum R (2 * D.degree) (setEnd D.chords) x

/-- The state sum of the diagram of chords given by distinct ends, with any bound for the
heights. -/
theorem lieValue_ofRaw (x : Fin n → A) {α : Type*} [Fintype α] [DecidableEq α]
    {e : α × Bool → ι × ℕ}
    (he : Function.Injective e) {S : Finset (Sym2 (ι × ℕ))}
    (hS : (S : Set (Sym2 (ι × ℕ))) = Set.range fun a => s(e (a, false), e (a, true))) {H : ℕ}
    (hH : ∀ p, (e p).2 < H) :
    (ofRaw S).lieValue R x = stateSum R H e x := by
  classical
  obtain rfl : S = Finset.univ.image fun a => s(e (a, false), e (a, true)) :=
    Finset.coe_injective (by rw [hS, Finset.coe_image, Finset.coe_univ, Set.image_univ])
  have hv := isValid_image_pair he
  have hchords := chords_ofRaw_of_isValid hv
  set P := Finset.univ.image e with hP
  have hmem : ∀ p, e p ∈ P := fun p => Finset.mem_image_of_mem _ (Finset.mem_univ p)
  have hr : Function.Injective (rank P ∘ e) := fun p q hpq =>
    he (rank_injOn P (hmem p) (hmem q) hpq)
  set E := ofRaw (Finset.univ.image fun a => s(e (a, false), e (a, true))) with hE
  have hset : (E.chords : Set (Sym2 (ι × ℕ))) =
      Set.range fun a => s((rank P ∘ e) (a, false), (rank P ∘ e) (a, true)) := by
    rw [hchords, Raw.normalize, points_image_pair, Finset.image_image, Finset.coe_image,
      Finset.coe_univ, Set.image_univ]
    rfl
  have hb : ∀ p, (rank P (e p)).2 < 2 * E.degree := by
    intro p
    refine E.snd_lt_two_mul_degree ?_
    rw [hchords, Raw.normalize, points_image, points_image_pair]
    exact Finset.mem_image_of_mem _ (hmem p)
  rw [stateSum_rank he x hH hb]
  exact stateSum_eq_of_range_eq _ (setEnd_injective E.isValid_chords) hr x
    ((range_setEnd E.chords).trans hset)

/-- The state sum of the empty diagram is `1`. -/
theorem lieValue_one (x : Fin n → A) : (1 : Diagram ι).lieValue R x = 1 := by
  have : IsEmpty (1 : Diagram ι).chords := ⟨fun a => by
    have := a.2
    simp only [chords_one] at this
    exact Finset.notMem_empty _ this⟩
  exact stateSum_of_isEmpty _ _ x

/-- The state sum of a stacked diagram is the product of the state sums. -/
theorem lieValue_mul (x : Fin n → A) (D E : Diagram ι) :
    (D * E).lieValue R x = D.lieValue R x * E.lieValue R x := by
  classical
  set N := 2 * E.degree with hN
  set M := 2 * D.degree with hM
  have hlt : ∀ p, (setEnd E.chords p).2 < N := fun p =>
    E.snd_lt_two_mul_degree (setEnd_mem_points _ p)
  have hlt' : ∀ p, (setEnd D.chords p).2 < M := fun p =>
    D.snd_lt_two_mul_degree (setEnd_mem_points _ p)
  have hDE : D * E = ofRaw (E.chords ∪ D.chords.image
      (Sym2.map fun z : ι × ℕ => (z.1, z.2 + N))) := by
    rw [ofRaw_union_image_add D.isValid_chords E.isValid_chords (fun _ => N)
      (fun z hz => E.snd_lt_two_mul_degree hz), ofRaw_chords, ofRaw_chords]
  set e : (E.chords ⊕ D.chords) × Bool → ι × ℕ := fun p => Sum.elim
    (fun a => setEnd E.chords (a, p.2))
    (fun a => ((setEnd D.chords (a, p.2)).1, (setEnd D.chords (a, p.2)).2 + N)) p.1 with he_def
  have he : Function.Injective e := by
    rintro ⟨a | a, c⟩ ⟨b | b, d⟩ h <;>
      simp only [he_def, Sum.elim_inl, Sum.elim_inr] at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (setEnd_injective E.isValid_chords h)
      rfl
    · have := hlt (a, c)
      rw [h] at this
      simp only at this
      omega
    · have := hlt (b, d)
      rw [← h] at this
      simp only at this
      omega
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj
        (setEnd_injective D.isValid_chords (Prod.ext h1 (Nat.add_right_cancel h2)))
      rfl
  have hset : ((E.chords ∪ D.chords.image (Sym2.map fun z : ι × ℕ => (z.1, z.2 + N)) :
      Finset (Sym2 (ι × ℕ))) : Set (Sym2 (ι × ℕ))) =
      Set.range fun a => s(e (a, false), e (a, true)) := by
    rw [Finset.coe_union, Finset.coe_image, ← range_setEnd E.chords, ← range_setEnd D.chords,
      ← Set.range_comp, ← Set.Sum.elim_range]
    exact congrArg Set.range (funext fun a => by cases a <;> rfl)
  rw [hDE, lieValue_ofRaw x he hset (H := N + M) ?_]
  · simp only [lieValue, stateSum]
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine (Equiv.sum_comp ((Equiv.prodComm _ _).trans
      (Equiv.sumArrowEquivProdArrow E.chords D.chords (Fin n)).symm) _).symm.trans
      (Finset.sum_congr rfl fun σ _ => ?_)
    obtain ⟨σD, σE⟩ := σ
    simp only [tensorVal, PiTensorProduct.tprod_mul_tprod]
    refine congrArg _ (funext fun i => ?_)
    rw [Pi.mul_apply, strandProd_add]
    congr 1
    · refine strandProd_congr fun h _ => ?_
      by_cases hz : (i, h) ∈ Set.range (setEnd D.chords)
      · obtain ⟨⟨a, c⟩, hac⟩ := hz
        rw [← hac, stateLabel_apply (setEnd_injective D.isValid_chords)]
        show stateLabel e x _ (e (Sum.inr a, c)) = _
        rw [stateLabel_apply he]
        rfl
      · rw [stateLabel_of_notMem _ _ _ hz, stateLabel_of_notMem]
        rintro ⟨⟨a | a, c⟩, hac⟩ <;> simp only [he_def, Sum.elim_inl, Sum.elim_inr] at hac
        · have := hlt (a, c)
          rw [hac] at this
          simp only at this
          omega
        · obtain ⟨h1, h2⟩ := Prod.mk.inj hac
          exact hz ⟨(a, c), Prod.ext h1 (Nat.add_right_cancel h2)⟩
    · refine strandProd_congr fun h hh => ?_
      by_cases hz : (i, h) ∈ Set.range (setEnd E.chords)
      · obtain ⟨⟨a, c⟩, hac⟩ := hz
        rw [← hac, stateLabel_apply (setEnd_injective E.isValid_chords)]
        exact stateLabel_apply he x _ (Sum.inl a, c)
      · rw [stateLabel_of_notMem _ _ _ hz, stateLabel_of_notMem]
        rintro ⟨⟨a | a, c⟩, hac⟩ <;> simp only [he_def, Sum.elim_inl, Sum.elim_inr] at hac
        · exact hz ⟨(a, c), hac⟩
        · have := (Prod.mk.inj hac).2
          omega
  · rintro ⟨a | a, c⟩
    · have := hlt (a, c)
      simp only [he_def, Sum.elim_inl]
      omega
    · have := hlt' (a, c)
      simp only [he_def, Sum.elim_inr]
      omega

variable (R) in
/-- The state sum as a multiplicative map on diagrams. -/
def lieValueHom (x : Fin n → A) : Diagram ι →* ⨂[R] _ : ι, A where
  toFun := lieValue R x
  map_one' := lieValue_one x
  map_mul' := lieValue_mul x

/-- The state sum of a raw chord set with one more chord, split at this chord and at another
chord of the set. -/
theorem lieValue_insert (x : Fin n → A) {S : Finset (Sym2 (ι × ℕ))} (hS : IsValid S)
    {P Q X Y : ι × ℕ} (hPQ : s(P, Q) ∈ S) (hXY : X ≠ Y) (hX : X ∉ points S)
    (hY : Y ∉ points S) {H : ℕ} (hH : ∀ z ∈ points S, z.2 < H) (hXH : X.2 < H)
    (hYH : Y.2 < H) :
    (ofRaw (insert s(X, Y) S)).lieValue R x = ∑ b, ∑ a, ∑ σ : ↥(S.erase s(P, Q)) → Fin n,
      tensorVal R H (Function.update (Function.update (Function.update (Function.update
        (stateLabel (setEnd (S.erase s(P, Q))) x σ) X (x b)) Q (x a)) P (x a)) Y (x b)) := by
  set S' := S.erase s(P, Q) with hS'
  have hsub : ∀ {c}, c ∈ S' → c ∈ S := fun hc => Finset.mem_of_mem_erase hc
  have he₀ : Function.Injective (setEnd S') := setEnd_injective
    ⟨fun c hc => hS.1 c (hsub hc), fun c hc c' hc' => hS.2 c (hsub hc) c' (hsub hc')⟩
  have hmem : ∀ p, setEnd S' p ∈ points S := fun p =>
    mem_points.mpr ⟨_, hsub p.1.2, setEnd_mem S' p⟩
  have hP : P ∈ points S := mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_left P Q⟩
  have hQ : Q ∈ points S := mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_right P Q⟩
  have hPQne : P ≠ Q := fun h => hS.1 _ hPQ (Sym2.mk_isDiag_iff.mpr h)
  have hnP : ∀ p, setEnd S' p ≠ P := fun p hp => (Finset.mem_erase.mp p.1.2).1
    (hS.eq_of_mem (hsub p.1.2) hPQ (hp ▸ setEnd_mem S' p) (Sym2.mem_mk_left P Q))
  have hnQ : ∀ p, setEnd S' p ≠ Q := fun p hp => (Finset.mem_erase.mp p.1.2).1
    (hS.eq_of_mem (hsub p.1.2) hPQ (hp ▸ setEnd_mem S' p) (Sym2.mem_mk_right P Q))
  have hnX : ∀ p, setEnd S' p ≠ X := fun p hp => hX (hp ▸ hmem p)
  have hnY : ∀ p, setEnd S' p ≠ Y := fun p hp => hY (hp ▸ hmem p)
  have hXP : X ≠ P := fun h => hX (h ▸ hP)
  have hXQ : X ≠ Q := fun h => hX (h ▸ hQ)
  have hYP : Y ≠ P := fun h => hY (h ▸ hP)
  have hYQ : Y ≠ Q := fun h => hY (h ▸ hQ)
  set e : Option (Option S') × Bool → ι × ℕ := fun p =>
    p.1.elim (if p.2 then Y else X) fun q =>
      q.elim (if p.2 then Q else P) fun a => setEnd S' (a, p.2) with he_def
  have he : Function.Injective e := by
    rintro ⟨_ | _ | a, c⟩ ⟨_ | _ | b, d⟩ h <;>
      simp only [he_def, Option.elim_none, Option.elim_some] at h
    · cases c <;> cases d <;> simp at h ⊢ <;> exact absurd h (by first
        | exact hXY | exact hXY.symm)
    · cases c <;> cases d <;> simp at h <;> exact absurd h (by first
        | exact hXP | exact hXQ | exact hYP | exact hYQ)
    · cases c <;> simp at h <;> first | exact absurd h.symm (hnX _) | exact absurd h.symm (hnY _)
    · cases c <;> cases d <;> simp at h <;> exact absurd h.symm (by first
        | exact hXP | exact hXQ | exact hYP | exact hYQ)
    · cases c <;> cases d <;> simp at h ⊢ <;> exact absurd h (by first
        | exact hPQne | exact hPQne.symm)
    · cases c <;> simp at h <;> first | exact absurd h.symm (hnP _) | exact absurd h.symm (hnQ _)
    · cases d <;> simp at h <;> first | exact absurd h (hnX _) | exact absurd h (hnY _)
    · cases d <;> simp at h <;> first | exact absurd h (hnP _) | exact absurd h (hnQ _)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (he₀ h)
      rfl
  have hcoe : ((insert s(X, Y) S : Finset (Sym2 (ι × ℕ))) : Set (Sym2 (ι × ℕ))) =
      Set.range fun a => s(e (a, false), e (a, true)) := by
    ext c
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Set.mem_range]
    constructor
    · rintro (rfl | hc)
      · exact ⟨none, rfl⟩
      · by_cases hcPQ : c = s(P, Q)
        · exact ⟨some none, hcPQ.symm⟩
        · exact ⟨some (some ⟨c, Finset.mem_erase.mpr ⟨hcPQ, hc⟩⟩), mk_setEnd S' _⟩
    · rintro ⟨_ | _ | a, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr hPQ
      · exact Or.inr (Eq.mpr (congrArg (· ∈ S) (mk_setEnd S' a)) (hsub a.2))
  have hlt : ∀ p, (e p).2 < H := by
    rintro ⟨_ | _ | a, c⟩
    · cases c
      · exact hXH
      · exact hYH
    · cases c
      · exact hH _ hP
      · exact hH _ hQ
    · exact hH _ (hmem (a, c))
  rw [lieValue_ofRaw x he hcoe hlt, stateSum]
  refine (Equiv.sum_comp ((Equiv.piOptionEquivProd (β := fun _ => Fin n)).trans
    ((Equiv.refl (Fin n)).prodCongr Equiv.piOptionEquivProd)).symm _).symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun σ _ => ?_
  refine congrArg (tensorVal R H) (funext fun z => ?_)
  by_cases hz : z ∈ Set.range e
  · obtain ⟨⟨_ | _ | q, c⟩, rfl⟩ := hz <;> rw [stateLabel_apply he]
    · cases c
      · show x b = (Function.update _ Y (x b) : ι × ℕ → A) X
        rw [Function.update_of_ne hXY, Function.update_of_ne hXP, Function.update_of_ne hXQ,
          Function.update_self]
      · show x b = (Function.update _ Y (x b) : ι × ℕ → A) Y
        rw [Function.update_self]
    · cases c
      · show x a = (Function.update _ Y (x b) : ι × ℕ → A) P
        rw [Function.update_of_ne hYP.symm, Function.update_self]
      · show x a = (Function.update _ Y (x b) : ι × ℕ → A) Q
        rw [Function.update_of_ne hYQ.symm, Function.update_of_ne hPQne.symm,
          Function.update_self]
    · show x (σ q) = (Function.update _ Y (x b) : ι × ℕ → A) (setEnd S' (q, c))
      rw [Function.update_of_ne (hnY _), Function.update_of_ne (hnP _),
        Function.update_of_ne (hnQ _), Function.update_of_ne (hnX _)]
      exact (stateLabel_apply he₀ x σ (q, c)).symm
  · have hzne : ∀ p, z ≠ e p := fun p hp => hz ⟨p, hp.symm⟩
    rw [stateLabel_of_notMem _ _ _ hz,
      Function.update_of_ne (show z ≠ Y from hzne (none, true)),
      Function.update_of_ne (show z ≠ P from hzne (some none, false)),
      Function.update_of_ne (show z ≠ Q from hzne (some none, true)),
      Function.update_of_ne (show z ≠ X from hzne (none, false)), stateLabel_of_notMem]
    rintro ⟨⟨q, c⟩, hq⟩
    exact hz ⟨(some (some q), c), hq⟩

omit [DecidableEq ι] in
/-- A label just below a place minus the same label just above it is the commutator at the
place. -/
theorem tensorVal_below_sub_above [DecidableEq ι] {H : ℕ} (m : ι × ℕ → A) {i : ι} {h : ℕ}
    (hh : 1 ≤ h) (hH : h + 1 < H) (h0 : m (i, h - 1) = 1) (h1 : m (i, h) = 1)
    (h2 : m (i, h + 1) = 1) (a b : A) :
    tensorVal R H (Function.update (Function.update m (i, h) a) (i, h - 1) b) -
        tensorVal R H (Function.update (Function.update m (i, h) a) (i, h + 1) b) =
      tensorVal R H (Function.update m (i, h) (a * b - b * a)) := by
  obtain ⟨L, hL⟩ := exists_linearMap_tensorVal R (H := H) m (z := (i, h)) (by show h < H; omega)
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h0 ⊢
  rw [(tensorVal_merge R m (by omega) h0 h1 a b).1, Function.update_comm (by simp),
    (tensorVal_merge R m (by omega) h1 h2 b a).2, hL, hL, hL, map_sub]

/-- The state sums of an invariant family satisfy the four-term relations. -/
theorem lieValue_fourTerm {x : Fin n → A} (hx : IsInvariantFamily R x) {T : Fin 4 → Diagram ι}
    (hT : IsFourTermQuad T) :
    (T 0).lieValue R x + (T 2).lieValue R x = (T 1).lieValue R x + (T 3).lieValue R x := by
  obtain ⟨S, P, Q, X, hS, hmod, hPQ, hX, rfl⟩ := hT
  have hP : P ∈ points S := mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_left P Q⟩
  have hQ : Q ∈ points S := mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_right P Q⟩
  have hPQne : P ≠ Q := fun h => hS.1 _ hPQ (Sym2.mk_isDiag_iff.mpr h)
  have hn : ∀ {Y : ι × ℕ}, Y.2 % 4 ≠ 2 → Y ∉ points S := fun hY h => hY (hmod _ h)
  have hPm := hmod P hP
  have hQm := hmod Q hQ
  have hXP : X ≠ P := fun h => by rw [h] at hX; omega
  have hXQ : X ≠ Q := fun h => by rw [h] at hX; omega
  set H := (points S).sup Prod.snd + X.2 + 2 with hH
  have hPle := snd_le_sup hP
  have hQle := snd_le_sup hQ
  have hSH : ∀ z ∈ points S, z.2 < H := fun z hz => by
    have := snd_le_sup hz
    omega
  set S' := S.erase s(P, Q)
  set m₀ : (↥S' → Fin n) → ι × ℕ → A := fun σ => stateLabel (setEnd S') x σ with hm₀
  have hone : ∀ {Z : ι × ℕ} σ, (Z ∉ points S ∨ Z = P ∨ Z = Q) → m₀ σ Z = 1 := by
    intro Z σ hZ
    refine stateLabel_of_notMem _ _ _ ?_
    rintro ⟨p, rfl⟩
    have hp := Finset.mem_erase.mp p.1.2
    rcases hZ with hZ | hZ | hZ
    · exact hZ (mem_points.mpr ⟨_, hp.2, setEnd_mem S' p⟩)
    · exact hp.1 (hS.eq_of_mem hp.2 hPQ (setEnd_mem S' p) (hZ ▸ Sym2.mem_mk_left P Q))
    · exact hp.1 (hS.eq_of_mem hp.2 hPQ (setEnd_mem S' p) (hZ ▸ Sym2.mem_mk_right P Q))
  have hbil : ∀ σ b, ∃ F : A →ₗ[R] A →ₗ[R] ⨂[R] _ : ι, A, ∀ u v, tensorVal R H
      (Function.update (Function.update (Function.update (m₀ σ) X (x b)) Q v) P u) = F u v :=
    fun σ b => exists_bilin_tensorVal R _ hPQne (by omega) (by omega)
  choose F hF using hbil
  have key : ∀ Y : ι × ℕ, (Y.2 % 4 = 1 ∨ Y.2 % 4 = 3) → Y.2 < H →
      (ofRaw (insert s(X, Y) S)).lieValue R x = ∑ b, ∑ a, ∑ σ : ↥S' → Fin n,
        tensorVal R H (Function.update (Function.update (Function.update (Function.update
          (m₀ σ) X (x b)) Q (x a)) P (x a)) Y (x b)) := fun Y hY hYH =>
    lieValue_insert x hS hPQ (fun h => by rw [h] at hX; omega) (hn (by omega)) (hn (by omega))
      hSH (by omega) hYH
  have hk : ∀ {Z : ι × ℕ}, Z.2 % 4 = 2 → ∀ k, k = Z.2 - 1 ∨ k = Z.2 + 1 →
      (Z.1, k) ∉ points S ∧ (Z.1, k) ≠ X ∧ (Z.1, k) ≠ P ∧ (Z.1, k) ≠ Q := by
    intro Z hZ k hk
    refine ⟨hn (by simp only; omega), ?_, ?_, ?_⟩ <;> intro h
    · rw [← h] at hX; simp only at hX; omega
    · rw [← h] at hPm; simp only at hPm; omega
    · rw [← h] at hQm; simp only at hQm; omega
  have dP : ∀ σ b a, tensorVal R H (Function.update (Function.update (Function.update
        (Function.update (m₀ σ) X (x b)) Q (x a)) P (x a)) (P.1, P.2 - 1) (x b)) -
      tensorVal R H (Function.update (Function.update (Function.update
        (Function.update (m₀ σ) X (x b)) Q (x a)) P (x a)) (P.1, P.2 + 1) (x b)) =
      F σ b (x a * x b - x b * x a) (x a) := by
    intro σ b a
    obtain ⟨e1, e2, e3, e4⟩ := hk hPm _ (Or.inl rfl)
    obtain ⟨f1, f2, f3, f4⟩ := hk hPm _ (Or.inr rfl)
    have := tensorVal_below_sub_above (R := R) (H := H)
      (Function.update (Function.update (m₀ σ) X (x b)) Q (x a)) (i := P.1) (h := P.2)
      (by omega) (by omega)
      (by rw [Function.update_of_ne e4, Function.update_of_ne e2]; exact hone σ (Or.inl e1))
      (by rw [Function.update_of_ne hPQne, Function.update_of_ne hXP.symm]
          exact hone σ (Or.inr (Or.inl rfl)))
      (by rw [Function.update_of_ne f4, Function.update_of_ne f2]; exact hone σ (Or.inl f1))
      (x a) (x b)
    exact this.trans (hF σ b _ _)
  have dQ : ∀ σ b a, tensorVal R H (Function.update (Function.update (Function.update
        (Function.update (m₀ σ) X (x b)) Q (x a)) P (x a)) (Q.1, Q.2 - 1) (x b)) -
      tensorVal R H (Function.update (Function.update (Function.update
        (Function.update (m₀ σ) X (x b)) Q (x a)) P (x a)) (Q.1, Q.2 + 1) (x b)) =
      (F σ b).flip (x a * x b - x b * x a) (x a) := by
    intro σ b a
    obtain ⟨e1, e2, e3, e4⟩ := hk hQm _ (Or.inl rfl)
    obtain ⟨f1, f2, f3, f4⟩ := hk hQm _ (Or.inr rfl)
    rw [LinearMap.flip_apply, ← hF, Function.update_comm hPQne.symm,
      Function.update_comm hPQne.symm]
    exact tensorVal_below_sub_above (R := R) (H := H)
      (Function.update (Function.update (m₀ σ) X (x b)) P (x a)) (i := Q.1) (h := Q.2)
      (by omega) (by omega)
      (by rw [Function.update_of_ne e3, Function.update_of_ne e2]; exact hone σ (Or.inl e1))
      (by rw [Function.update_of_ne hPQne.symm, Function.update_of_ne hXQ.symm]
          exact hone σ (Or.inr (Or.inr rfl)))
      (by rw [Function.update_of_ne f3, Function.update_of_ne f2]; exact hone σ (Or.inl f1))
      (x a) (x b)
  show (ofRaw (insert s(X, (P.1, P.2 - 1)) S)).lieValue R x +
      (ofRaw (insert s(X, (Q.1, Q.2 - 1)) S)).lieValue R x =
    (ofRaw (insert s(X, (P.1, P.2 + 1)) S)).lieValue R x +
      (ofRaw (insert s(X, (Q.1, Q.2 + 1)) S)).lieValue R x
  rw [← sub_eq_zero, add_sub_add_comm, key (P.1, P.2 - 1) (by simp only; omega) (by simp only; omega),
    key (P.1, P.2 + 1) (by simp only; omega) (by simp only; omega),
    key (Q.1, Q.2 - 1) (by simp only; omega) (by simp only; omega),
    key (Q.1, Q.2 + 1) (by simp only; omega) (by simp only; omega)]
  simp only [← Finset.sum_sub_distrib, dP, dQ]
  simp only [← LinearMap.sum_apply]
  exact sum_commutator_eq_zero hx (fun b => ∑ σ, F σ b) (fun b => ∑ σ, (F σ b).flip)
    fun b u v => by simp [LinearMap.sum_apply]

end Diagram

namespace ChordAlgebra

variable (R) in
/-- The weight of chord diagrams on strands for an invariant family of an algebra `A`, as an
algebra map to the tensor power of `A`. -/
def lieWeight {x : Fin n → A} (hx : Raw.IsInvariantFamily R x) :
    ChordAlgebra R ι →ₐ[R] ⨂[R] _ : ι, A :=
  lift R ι (Diagram.lieValueHom R x)
    (fun a b hab => lift_rel R (Diagram.lieValueHom R x)
      (fun _ _ _ r hpq => Diagram.lieValue_fourTerm hx (Diagram.isFourTermQuad_fourTerm hpq r))
      a b hab)

/-- The weight of the class of a diagram is its state sum. -/
theorem lieWeight_of {x : Fin n → A} (hx : Raw.IsInvariantFamily R x) (D : Diagram ι) :
    lieWeight R hx (of R ι D) = D.lieValue R x :=
  lift_of R _ _ D

/-- The weight of a chord is the sum over the family of each member at both its ends. -/
theorem lieWeight_chord {x : Fin n → A} (hx : Raw.IsInvariantFamily R x) {i j : ι} (hij : i ≠ j) :
    lieWeight R hx (of R ι (Diagram.chord i j)) =
      ∑ a, PiTensorProduct.tprod R
        (Function.update (Function.update (fun _ => (1 : A)) i (x a)) j (x a)) := by
  rw [lieWeight_of, Diagram.chord]
  set e : Unit × Bool → ι × ℕ := fun p => if p.2 then (j, 1) else (i, 0) with he_def
  have he : Function.Injective e := by
    rintro ⟨⟨⟩, c⟩ ⟨⟨⟩, d⟩ h
    cases c <;> cases d <;> simp [he_def] at h ⊢
  rw [Diagram.lieValue_ofRaw x he (H := 2) (by ext c; simp only [he_def, Finset.coe_singleton, Set.mem_singleton_iff, Set.range_const, if_false, if_true, Bool.false_eq_true])
    (by rintro ⟨_, c⟩; cases c <;> simp [he_def]), Raw.stateSum]
  refine (Equiv.sum_comp (Equiv.funUnique Unit (Fin n)).symm _).symm.trans
    (Finset.sum_congr rfl fun a _ => congrArg (PiTensorProduct.tprod R) (funext fun s => ?_))
  have h0 : Raw.stateLabel e x ((Equiv.funUnique Unit (Fin n)).symm a) (s, 0) =
      if s = i then x a else 1 := by
    split_ifs with hs
    · subst hs
      exact Raw.stateLabel_apply he x _ ((), false)
    · refine Raw.stateLabel_of_notMem _ _ _ ?_
      rintro ⟨⟨_, c⟩, hc⟩
      cases c <;> simp [he_def] at hc
      exact hs hc.symm
  have h1 : Raw.stateLabel e x ((Equiv.funUnique Unit (Fin n)).symm a) (s, 1) =
      if s = j then x a else 1 := by
    split_ifs with hs
    · subst hs
      exact Raw.stateLabel_apply he x _ ((), true)
    · refine Raw.stateLabel_of_notMem _ _ _ ?_
      rintro ⟨⟨_, c⟩, hc⟩
      cases c <;> simp [he_def] at hc
      exact hs hc.symm
  rw [Raw.strandProd_succ, Raw.strandProd_succ, Raw.strandProd_zero, mul_one, h0, h1]
  by_cases hj : s = j
  · subst hj
    simp [Ne.symm hij]
  · rw [if_neg hj, Function.update_of_ne hj, one_mul]
    by_cases hi : s = i
    · subst hi
      simp
    · simp [hi]

end ChordAlgebra

end StrandChord

end
