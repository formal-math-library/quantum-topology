/-
A morphism at consecutive ends passes to the images.
-/
import Canon.Lemmas.Skein.SLnTriangle.BandMorphism
import Canon.Lemmas.Skein.SLnTriangle.LocalEnds

/-!
# Local morphisms at the wall

Two banded webs that agree outside a set, inside which their ends are consecutive in height and in
one band, have band words that differ only there.  So if the entries of the one are those of the
other composed with a morphism on these ends that is flippable and moves across both corners, so
are the images.

## Main results

* `Skein.SLnTriangle.IsTriangleImage.eq_sum_of_local`: the images.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory Set SLnSkein SLnSkein.VectorCat

noncomputable section

universe w

namespace Skein.SLnTriangle

variable {n : ℕ} {R : Type*} [CommRing R] {v : Rˣ} {B : Type w} [Ring B] [Algebra R B]
  {ε : StatedSLnSkein n halfPlaneOrientation R v →ₗ[R] R} {T T' : Bool → Fin n → Fin n → B}
  {P P' P₀ P₁ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}

/-- Banded webs are banded by their oriented framed points. -/
theorem IsBanded.of_frames_eq (h : IsBanded P) (hf : P'.frames = P.frames) : IsBanded P' :=
  fun z hz => h z (by rwa [FramedWeb.carrier, ← hf])

/-- A tensor product of morphisms that move across a corner moves across it. -/
theorem isEquivariant_tensorHom {A A' C C' : Word Bool} {T : Bool → Fin n → Fin n → B}
    {f : (⟨A⟩ : VectorCat R n v) ⟶ ⟨A'⟩} {g : (⟨C⟩ : VectorCat R n v) ⟶ ⟨C'⟩}
    (hf : IsEquivariant v T (mat f)) (hg : IsEquivariant v T (mat g)) :
    IsEquivariant v T (u := .tensor A C) (w := .tensor A' C')
      (mat (X := ⟨.tensor A C⟩) (Y := ⟨.tensor A' C'⟩) (f ⊗ₘ g)) := by
  have h := (IsEquivariant.whiskerRight hf C).comp (IsEquivariant.whiskerLeft A' hg)
  rw [← MonoidalCategory.tensorHom_def] at h
  exact (congrArg (IsEquivariant (u := .tensor A C) (w := .tensor A' C') v T)
    (GenBraiding.NatObj.tensorHom_val f.1 g.1)).mpr h

/-- The identity moves across every corner. -/
theorem isEquivariant_id {A : Word Bool} (T : Bool → Fin n → Fin n → B) :
    IsEquivariant v T (mat (𝟙 (⟨A⟩ : VectorCat R n v))) := .id _

/-- The entries of an identity. -/
theorem mat_id_apply {A : Word Bool} (a a' : ((vectorBraiding (R := R) n v).val A).ι) :
    mat (𝟙 (⟨A⟩ : VectorCat R n v)) a a' = if a = a' then 1 else 0 :=
  RMat.id_apply _ _ _

/-- The entries of a morphism between identities. -/
theorem mat_insert_apply {L U U' H : Word Bool} (f : (⟨U⟩ : VectorCat R n v) ⟶ ⟨U'⟩)
    (l l' : ((vectorBraiding (R := R) n v).val L).ι) (p q)
    (r r' : ((vectorBraiding (R := R) n v).val H).ι) :
    mat (X := ⟨.tensor L (.tensor U H)⟩) (Y := ⟨.tensor L (.tensor U' H)⟩)
        (𝟙 (⟨L⟩ : VectorCat R n v) ⊗ₘ (f ⊗ₘ 𝟙 (⟨H⟩ : VectorCat R n v))) (l, (p, r)) (l', (q, r')) =
      if l = l' ∧ r = r' then mat f p q else 0 := by
  refine (mat_tensorHom_apply (A := L) (A' := L) (C := .tensor U H) (C' := .tensor U' H) _ _ _
    _).trans ?_
  refine (congrArg₂ (· * ·) (mat_id_apply l l')
    ((mat_tensorHom_apply f (𝟙 (⟨H⟩ : VectorCat R n v)) _ _).trans
      (congrArg (mat f p q * ·) (mat_id_apply r r')))).trans ?_
  split_ifs <;> simp_all

/-- A word of ends can be rebracketed. -/
theorem IsEndWord.of_leaves_eq {L L' : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)}
    (h : IsEndWord P L) (he : L'.leaves = L.leaves) : IsEndWord P L' := by
  obtain ⟨hs, hp⟩ := h
  exact ⟨he ▸ hs, he ▸ hp⟩

variable (ε) in
/-- The entries of the half-plane functional on `P₀` are those on `P₁` composed with `f`: the webs
are stated by `q` and by `p` at the ends in `D`, and in the same way outside. -/
def IsLocalRelation (D : Set (EuclideanHalfSpace 2 × ℝ))
    (P₀ P₁ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n)
    {u₀ u₁ : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)}
    (f : (⟨u₁.map Prod.snd⟩ : VectorCat R n v) ⟶ ⟨u₀.map Prod.snd⟩) : Prop :=
  ∀ (W₀ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n)
    (Out : Fin n → Set (EuclideanHalfSpace 2 × ℝ)) (q)
    (W : ((vectorBraiding (R := R) n v).val (u₁.map Prod.snd)).ι →
      FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n),
    (∀ k, Disjoint (Out k) D) → W₀.frames = P₀.frames → W₀.vertices = P₀.vertices →
    (∀ k, W₀.states k = Out k ∪ endStates u₀ q k) →
    (∀ p, (W p).frames = P₁.frames ∧ (W p).vertices = P₁.vertices ∧
      ∀ k, (W p).states k = Out k ∪ endStates u₁ p k) →
    ε (StatedSLnSkein.mk halfPlaneOrientation R v W₀) =
      ∑ p, mat f p q * ε (StatedSLnSkein.mk halfPlaneOrientation R v (W p))

variable (ε T T') in
/-- The image of `P₀` is the combination by `f` of the images of `P₁`, stated by all states at the
ends in `D`. -/
def IsLocalImage (D : Set (EuclideanHalfSpace 2 × ℝ))
    (P₀ P₁ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n)
    {u₀ u₁ : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)}
    (f : (⟨u₁.map Prod.snd⟩ : VectorCat R n v) ⟶ ⟨u₀.map Prod.snd⟩) : Prop :=
  ∀ (Out : Fin n → Set (EuclideanHalfSpace 2 × ℝ)) (q), (∀ k, Disjoint (Out k) D) →
    (∀ k, P₀.states k = Out k ∪ endStates u₀ q k) → ∀ X₀ : B, IsTriangleImage ε T T' P₀ X₀ →
    ∀ W : ((vectorBraiding (R := R) n v).val (u₁.map Prod.snd)).ι →
        FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n,
      (∀ p, (W p).frames = P₁.frames ∧ (W p).vertices = P₁.vertices ∧
        ∀ k, (W p).states k = Out k ∪ endStates u₁ p k) →
      ∀ X : ((vectorBraiding (R := R) n v).val (u₁.map Prod.snd)).ι → B,
        (∀ p, IsTriangleImage ε T T' (W p) (X p)) → X₀ = ∑ p, mat f p q • X p

open Classical in
/-- Morphisms on band words that act on some ends by `f` and are the identity on the rest. -/
theorem IsTriangleImage.eq_sum_collapse (hε : IsEvaluation ε)
    {D : Set (EuclideanHalfSpace 2 × ℝ)}
    {A M C A₀ M₀ C₀ u₀ u₁ : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)}
    (h₀ : IsBandWord P₀ A₀ M₀ C₀)
    (h₁ : IsBandWord P₁ A M C) (hb₁ : IsBanded P₁)
    {fA : (⟨A.map Prod.snd⟩ : VectorCat R n v) ⟶ ⟨A₀.map Prod.snd⟩}
    {fM : (⟨M.map Prod.snd⟩ : VectorCat R n v) ⟶ ⟨M₀.map Prod.snd⟩}
    {fC : (⟨C.map Prod.snd⟩ : VectorCat R n v) ⟶ ⟨C₀.map Prod.snd⟩}
    (hA : IsFlippable fA) (heA : IsEquivariant v (fun x => T !x) (mat fA))
    (hC : IsFlippable fC) (heC : IsEquivariant v (fun x => T' !x) (mat fC))
    (f : (⟨u₁.map Prod.snd⟩ : VectorCat R n v) ⟶ ⟨u₀.map Prod.snd⟩)
    (hu₀ : u₀.leaves.Pairwise fun p q => p.1.2 < q.1.2) (hu₀D : ∀ x ∈ u₀.leaves, x.1 ∈ D)
    {ρ : Type} [Fintype ρ] {O : ρ → Fin n → Set (EuclideanHalfSpace 2 × ℝ)}
    (hO : ∀ r k, Disjoint (O r k) D)
    (e₀ : ρ × ((vectorBraiding (R := R) n v).val (u₀.map Prod.snd)).ι ≃
      ((vectorBraiding (R := R) n v).val ((Word.tensor A₀ (.tensor M₀ C₀)).map Prod.snd)).ι)
    (e₁ : ρ × ((vectorBraiding (R := R) n v).val (u₁.map Prod.snd)).ι ≃
      ((vectorBraiding (R := R) n v).val ((Word.tensor A (.tensor M C)).map Prod.snd)).ι)
    (hs₀ : ∀ r q k, endStates (.tensor A₀ (.tensor M₀ C₀)) (e₀ (r, q)) k =
      O r k ∪ endStates u₀ q k)
    (hs₁ : ∀ r p k, endStates (.tensor A (.tensor M C)) (e₁ (r, p)) k =
      O r k ∪ endStates u₁ p k)
    (hc : ∀ r r' p q, mat fA (e₁ (r, p)).1 (e₀ (r', q)).1 *
        (mat fM (e₁ (r, p)).2.1 (e₀ (r', q)).2.1 * mat fC (e₁ (r, p)).2.2 (e₀ (r', q)).2.2) =
      if r = r' then mat f p q else 0)
    (hrel : IsLocalRelation ε D P₀ P₁ f) :
    IsLocalImage ε T T' D P₀ P₁ f := by
  intro Out q hOut hP₀ X₀ hX₀ W hW X hX
  choose Q hQf hQv hQs using h₁.isEndWord.exists_restate (R := R) (v := v)
  choose Y hY using fun i =>
    exists_isTriangleImage (T := T) (T' := T') hε (hb₁.of_frames_eq (hQf i))
  obtain ⟨j, hj⟩ := h₀.isEndWord.exists_states_eq (R := R) (v := v)
  obtain ⟨⟨r, q'⟩, rfl⟩ := e₀.surjective j
  have hin : ∀ {q k}, endStates (R := R) (v := v) (n := n) u₀ q k ⊆ D := by
    intro q k x hx
    obtain ⟨d, hd⟩ := exists_mem_leaves_of_mem_endStates _ _ hx
    exact hu₀D _ hd
  have hsame : ∀ k, O r k = Out k ∧ endStates u₀ q' k = endStates u₀ q k := fun k => by
    have h : Out k ∪ endStates u₀ q k = O r k ∪ endStates u₀ q' k := by rw [← hP₀, hj, hs₀]
    refine ⟨Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩,
      Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · rcases h.ge (Or.inl hx) with h' | h'
      exacts [h', absurd (hin h') (Set.disjoint_left.1 (hO r k) hx)]
    · rcases h.le (Or.inl hx) with h' | h'
      exacts [h', absurd (hin h') (Set.disjoint_left.1 (hOut k) hx)]
    · rcases h.ge (Or.inr hx) with h' | h'
      exacts [absurd (hin hx) (Set.disjoint_left.1 (hOut k) h'), h']
    · rcases h.le (Or.inr hx) with h' | h'
      exacts [absurd (hin hx) (Set.disjoint_left.1 (hO r k) h'), h']
  obtain rfl : q' = q := eq_of_endStates_eq u₀ hu₀ (funext fun k => (hsame k).2)
  have key := IsTriangleImage.eq_sum hε h₀ h₁ (fM := fM) hA heA hC heC Q
    (fun i => ⟨hQf i, hQv i, hQs i⟩) (fun W₀ a b c hf hv hs => ?_) hj hX₀ Y hY
  · rw [key]
    refine (Equiv.sum_comp e₁ _).symm.trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Equiv.toFun_as_coe, hc, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    have hQW : Q (e₁ (r, p)) = W p := FramedWeb.ext ((hQf _).trans (hW p).1.symm)
      ((hQv _).trans (hW p).2.1.symm) (funext fun k => by
        rw [hQs, hs₁, (hsame k).1, (hW p).2.2 k])
    have hYp := hY (e₁ (r, p))
    rw [hQW] at hYp
    rw [hYp.unique (hX p)]
  · obtain ⟨⟨r', q''⟩, hrq⟩ := e₀.surjective (a, (b, c))
    have hj' : ∀ k, W₀.states k = O r' k ∪ endStates u₀ q'' k := fun k => by
      rw [hs, ← hrq, hs₀]
    rw [hrel W₀ (O r') q'' (fun p => Q (e₁ (r', p))) (hO r') hf hv hj'
      (fun p => ⟨hQf _, hQv _, fun k => by rw [hQs, hs₁]⟩)]
    refine Eq.trans ?_ (Equiv.sum_comp e₁ _)
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hc' : ∀ r₁, mat fA (e₁ (r₁, p)).1 a *
        (mat fM (e₁ (r₁, p)).2.1 b * mat fC (e₁ (r₁, p)).2.2 c) =
        if r₁ = r' then mat f p q'' else 0 := fun r₁ => by
      have := hc r₁ r' p q''
      rwa [hrq] at this
    simp only [hc', ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The band of a height in the bands. -/
theorem bandValue_le_of_lt {h s : ℝ} {t : ℝ} (hh : |h - bandValue t| < Real.pi / 2)
    (hlt : h < bandValue s + Real.pi / 2) : bandValue t ≤ bandValue s := by
  have := Real.pi_pos
  by_contra hne
  have h' : bandValue s + Real.pi ≤ bandValue t := by
    revert hne
    unfold bandValue
    split_ifs <;> intro hne <;> linarith
  linarith [(abs_lt.1 hh).1]

/-- The band of a height in the bands. -/
theorem le_bandValue_of_lt {h s : ℝ} {t : ℝ} (hh : |h - bandValue t| < Real.pi / 2)
    (hlt : bandValue s - Real.pi / 2 < h) : bandValue s ≤ bandValue t := by
  have := Real.pi_pos
  by_contra hne
  have h' : bandValue t + Real.pi ≤ bandValue s := by
    revert hne
    unfold bandValue
    split_ifs <;> intro hne <;> linarith
  linarith [(abs_lt.1 hh).2]

/-- The states of the outer ends are outside. -/
theorem disjoint_endStates {D : Set (EuclideanHalfSpace 2 × ℝ)}
    (L : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)) (hL : ∀ x ∈ L.leaves, x.1 ∉ D)
    (j : ((vectorBraiding (R := R) n v).val (L.map Prod.snd)).ι) (k : Fin n) :
    Disjoint (endStates L j k) D := Set.disjoint_left.2 fun x hx => by
  obtain ⟨d, hd⟩ := exists_mem_leaves_of_mem_endStates L j hx
  exact hL _ hd

open Classical in
/-- A morphism at ends in the first band passes to the images. -/
theorem IsTriangleImage.eq_sum_first (hε : IsEvaluation ε)
    {D : Set (EuclideanHalfSpace 2 × ℝ)}
    {l r M C u₀ u₁ : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)}
    (f : (⟨u₁.map Prod.snd⟩ : VectorCat R n v) ⟶ ⟨u₀.map Prod.snd⟩)
    (hf : IsFlippable f) (he : IsEquivariant v (fun x => T !x) (mat f))
    (h₀ : IsBandWord P₀ (.tensor l (.tensor u₀ r)) M C)
    (h₁ : IsBandWord P₁ (.tensor l (.tensor u₁ r)) M C)
    (hb₁ : IsBanded P₁) (hu₀ : u₀.leaves.Pairwise fun p q => p.1.2 < q.1.2)
    (hu₀D : ∀ x ∈ u₀.leaves, x.1 ∈ D)
    (hD : ∀ x ∈ l.leaves ++ r.leaves ++ (M.leaves ++ C.leaves), x.1 ∉ D)
    (hrel : IsLocalRelation ε D P₀ P₁ f) : IsLocalImage ε T T' D P₀ P₁ f := by
  refine IsTriangleImage.eq_sum_collapse hε h₀ h₁ hb₁
    (fA := (𝟙 (⟨l.map Prod.snd⟩ : VectorCat R n v)) ⊗ₘ
      (f ⊗ₘ (𝟙 (⟨r.map Prod.snd⟩ : VectorCat R n v))))
    (fM := (𝟙 (⟨M.map Prod.snd⟩ : VectorCat R n v)))
    (fC := (𝟙 (⟨C.map Prod.snd⟩ : VectorCat R n v)))
    ((IsFlippable.id _).tensor (hf.tensor (IsFlippable.id _)))
    (isEquivariant_tensorHom (isEquivariant_id _)
      (isEquivariant_tensorHom he (isEquivariant_id _))) (IsFlippable.id _)
    (isEquivariant_id _) f hu₀ hu₀D
    (ρ := ((vectorBraiding (R := R) n v).val (l.map Prod.snd)).ι ×
      ((vectorBraiding (R := R) n v).val (r.map Prod.snd)).ι ×
      ((vectorBraiding (R := R) n v).val (M.map Prod.snd)).ι ×
      ((vectorBraiding (R := R) n v).val (C.map Prod.snd)).ι)
    (O := fun s k => endStates l s.1 k ∪ endStates r s.2.1 k ∪
      (endStates M s.2.2.1 k ∪ endStates C s.2.2.2 k))
    (fun s k => ?_)
    { toFun := fun x => ((x.1.1, (x.2, x.1.2.1)), (x.1.2.2.1, x.1.2.2.2))
      invFun := fun j => ((j.1.1, j.1.2.2, j.2.1, j.2.2), j.1.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    { toFun := fun x => ((x.1.1, (x.2, x.1.2.1)), (x.1.2.2.1, x.1.2.2.2))
      invFun := fun j => ((j.1.1, j.1.2.2, j.2.1, j.2.2), j.1.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (fun s q k => ?_) (fun s p k => ?_) (fun s s' p q => ?_) hrel
  · have h : ∀ (L : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)) (j),
        (∀ x ∈ L.leaves, x ∈ l.leaves ++ r.leaves ++ (M.leaves ++ C.leaves)) →
          Disjoint (endStates (R := R) (v := v) L j k) D :=
      fun L j hL => disjoint_endStates L (fun x hx => hD x (hL x hx)) j k
    exact ((h l _ fun x hx => by simp [hx]).union_left (h r _ fun x hx => by simp [hx])).union_left
      ((h M _ fun x hx => by simp [hx]).union_left (h C _ fun x hx => by simp [hx]))
  · simp only [endStates]
    ac_rfl
  · simp only [endStates]
    ac_rfl
  · refine (congrArg₂ (· * ·) (mat_insert_apply f _ _ _ _ _ _)
        (congrArg₂ (· * ·) (mat_id_apply s.2.2.1 s'.2.2.1)
          (mat_id_apply s.2.2.2 s'.2.2.2))).trans ?_
    obtain ⟨s₁, s₂, s₃, s₄⟩ := s
    obtain ⟨s₁', s₂', s₃', s₄'⟩ := s'
    simp only [Prod.mk.injEq]
    split_ifs <;> simp_all

open Classical in
/-- A morphism at ends in the middle band passes to the images. -/
theorem IsTriangleImage.eq_sum_middle (hε : IsEvaluation ε)
    {D : Set (EuclideanHalfSpace 2 × ℝ)}
    {l r M C u₀ u₁ : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)}
    (f : (⟨u₁.map Prod.snd⟩ : VectorCat R n v) ⟶ ⟨u₀.map Prod.snd⟩)
    (h₀ : IsBandWord P₀ M (.tensor l (.tensor u₀ r)) C)
    (h₁ : IsBandWord P₁ M (.tensor l (.tensor u₁ r)) C)
    (hb₁ : IsBanded P₁) (hu₀ : u₀.leaves.Pairwise fun p q => p.1.2 < q.1.2)
    (hu₀D : ∀ x ∈ u₀.leaves, x.1 ∈ D)
    (hD : ∀ x ∈ l.leaves ++ r.leaves ++ (M.leaves ++ C.leaves), x.1 ∉ D)
    (hrel : IsLocalRelation ε D P₀ P₁ f) : IsLocalImage ε T T' D P₀ P₁ f := by
  refine IsTriangleImage.eq_sum_collapse hε h₀ h₁ hb₁
    (fA := (𝟙 (⟨M.map Prod.snd⟩ : VectorCat R n v)))
    (fM := (𝟙 (⟨l.map Prod.snd⟩ : VectorCat R n v)) ⊗ₘ
      (f ⊗ₘ (𝟙 (⟨r.map Prod.snd⟩ : VectorCat R n v))))
    (fC := (𝟙 (⟨C.map Prod.snd⟩ : VectorCat R n v)))
    (IsFlippable.id _) (isEquivariant_id _) (IsFlippable.id _)
    (isEquivariant_id _) f hu₀ hu₀D
    (ρ := ((vectorBraiding (R := R) n v).val (l.map Prod.snd)).ι ×
      ((vectorBraiding (R := R) n v).val (r.map Prod.snd)).ι ×
      ((vectorBraiding (R := R) n v).val (M.map Prod.snd)).ι ×
      ((vectorBraiding (R := R) n v).val (C.map Prod.snd)).ι)
    (O := fun s k => endStates l s.1 k ∪ endStates r s.2.1 k ∪
      (endStates M s.2.2.1 k ∪ endStates C s.2.2.2 k))
    (fun s k => ?_)
    { toFun := fun x => (x.1.2.2.1, ((x.1.1, (x.2, x.1.2.1)), x.1.2.2.2))
      invFun := fun j => ((j.2.1.1, j.2.1.2.2, j.1, j.2.2), j.2.1.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    { toFun := fun x => (x.1.2.2.1, ((x.1.1, (x.2, x.1.2.1)), x.1.2.2.2))
      invFun := fun j => ((j.2.1.1, j.2.1.2.2, j.1, j.2.2), j.2.1.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (fun s q k => ?_) (fun s p k => ?_) (fun s s' p q => ?_) hrel
  · have h : ∀ (L : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)) (j),
        (∀ x ∈ L.leaves, x ∈ l.leaves ++ r.leaves ++ (M.leaves ++ C.leaves)) →
          Disjoint (endStates (R := R) (v := v) L j k) D :=
      fun L j hL => disjoint_endStates L (fun x hx => hD x (hL x hx)) j k
    exact ((h l _ fun x hx => by simp [hx]).union_left (h r _ fun x hx => by simp [hx])).union_left
      ((h M _ fun x hx => by simp [hx]).union_left (h C _ fun x hx => by simp [hx]))
  · simp only [endStates]
    ac_rfl
  · simp only [endStates]
    ac_rfl
  · refine (congrArg₂ (· * ·) (mat_id_apply s.2.2.1 s'.2.2.1)
        (congrArg₂ (· * ·) (mat_insert_apply f _ _ _ _ _ _)
          (mat_id_apply s.2.2.2 s'.2.2.2))).trans ?_
    obtain ⟨s₁, s₂, s₃, s₄⟩ := s
    obtain ⟨s₁', s₂', s₃', s₄'⟩ := s'
    simp only [Prod.mk.injEq]
    split_ifs <;> simp_all

open Classical in
/-- A morphism at ends in the last band passes to the images. -/
theorem IsTriangleImage.eq_sum_last (hε : IsEvaluation ε)
    {D : Set (EuclideanHalfSpace 2 × ℝ)}
    {l r M C u₀ u₁ : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)}
    (f : (⟨u₁.map Prod.snd⟩ : VectorCat R n v) ⟶ ⟨u₀.map Prod.snd⟩)
    (hf : IsFlippable f) (he : IsEquivariant v (fun x => T' !x) (mat f))
    (h₀ : IsBandWord P₀ M C (.tensor l (.tensor u₀ r)))
    (h₁ : IsBandWord P₁ M C (.tensor l (.tensor u₁ r)))
    (hb₁ : IsBanded P₁) (hu₀ : u₀.leaves.Pairwise fun p q => p.1.2 < q.1.2)
    (hu₀D : ∀ x ∈ u₀.leaves, x.1 ∈ D)
    (hD : ∀ x ∈ l.leaves ++ r.leaves ++ (M.leaves ++ C.leaves), x.1 ∉ D)
    (hrel : IsLocalRelation ε D P₀ P₁ f) : IsLocalImage ε T T' D P₀ P₁ f := by
  refine IsTriangleImage.eq_sum_collapse hε h₀ h₁ hb₁
    (fA := (𝟙 (⟨M.map Prod.snd⟩ : VectorCat R n v)))
    (fM := (𝟙 (⟨C.map Prod.snd⟩ : VectorCat R n v)))
    (fC := (𝟙 (⟨l.map Prod.snd⟩ : VectorCat R n v)) ⊗ₘ
      (f ⊗ₘ (𝟙 (⟨r.map Prod.snd⟩ : VectorCat R n v))))
    (IsFlippable.id _) (isEquivariant_id _)
    ((IsFlippable.id _).tensor (hf.tensor (IsFlippable.id _)))
    (isEquivariant_tensorHom (isEquivariant_id _)
      (isEquivariant_tensorHom he (isEquivariant_id _))) f hu₀ hu₀D
    (ρ := ((vectorBraiding (R := R) n v).val (l.map Prod.snd)).ι ×
      ((vectorBraiding (R := R) n v).val (r.map Prod.snd)).ι ×
      ((vectorBraiding (R := R) n v).val (M.map Prod.snd)).ι ×
      ((vectorBraiding (R := R) n v).val (C.map Prod.snd)).ι)
    (O := fun s k => endStates l s.1 k ∪ endStates r s.2.1 k ∪
      (endStates M s.2.2.1 k ∪ endStates C s.2.2.2 k))
    (fun s k => ?_)
    { toFun := fun x => (x.1.2.2.1, (x.1.2.2.2, (x.1.1, (x.2, x.1.2.1))))
      invFun := fun j => ((j.2.2.1, j.2.2.2.2, j.1, j.2.1), j.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    { toFun := fun x => (x.1.2.2.1, (x.1.2.2.2, (x.1.1, (x.2, x.1.2.1))))
      invFun := fun j => ((j.2.2.1, j.2.2.2.2, j.1, j.2.1), j.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (fun s q k => ?_) (fun s p k => ?_) (fun s s' p q => ?_) hrel
  · have h : ∀ (L : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)) (j),
        (∀ x ∈ L.leaves, x ∈ l.leaves ++ r.leaves ++ (M.leaves ++ C.leaves)) →
          Disjoint (endStates (R := R) (v := v) L j k) D :=
      fun L j hL => disjoint_endStates L (fun x hx => hD x (hL x hx)) j k
    exact ((h l _ fun x hx => by simp [hx]).union_left (h r _ fun x hx => by simp [hx])).union_left
      ((h M _ fun x hx => by simp [hx]).union_left (h C _ fun x hx => by simp [hx]))
  · simp only [endStates]
    ac_rfl
  · simp only [endStates]
    ac_rfl
  · refine (congrArg₂ (· * ·) (mat_id_apply s.2.2.1 s'.2.2.1)
        (congrArg₂ (· * ·) (mat_id_apply s.2.2.2 s'.2.2.2)
          (mat_insert_apply f _ _ _ _ _ _))).trans ?_
    obtain ⟨s₁, s₂, s₃, s₄⟩ := s
    obtain ⟨s₁', s₂', s₃', s₄'⟩ := s'
    simp only [Prod.mk.injEq]
    split_ifs <;> simp_all

/-- **A morphism at consecutive ends in one band passes to the images.** -/
theorem IsTriangleImage.eq_sum_of_local (hε : IsEvaluation ε)
    {D : Set (EuclideanHalfSpace 2 × ℝ)} (hD : IsClosed D) {a b t₀ : ℝ}
    (hag : FramedWeb.AgreeOutside D P₀ P₁) (hb₀ : IsBanded P₀) (hb₁ : IsBanded P₁)
    {u₀ u₁ : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)}
    (hl₀ : ListsEndsIn P₀ D u₀) (hl₁ : ListsEndsIn P₁ D u₁)
    (hin₀ : ∀ x ∈ u₀.leaves, x.1.2 ∈ Icc a b ∧ bandValue (x.1.1.1 1) = bandValue t₀)
    (hin₁ : ∀ x ∈ u₁.leaves, x.1.2 ∈ Icc a b ∧ bandValue (x.1.1.1 1) = bandValue t₀)
    (hout₀ : ∀ p ∈ P₀.carrier \ D, p.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) →
      p.2 ∉ Icc a b)
    (hout₁ : ∀ p ∈ P₁.carrier \ D, p.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) →
      p.2 ∉ Icc a b)
    (ha : a < bandValue t₀ + Real.pi / 2) (hb : bandValue t₀ - Real.pi / 2 < b)
    (f : (⟨u₁.map Prod.snd⟩ : VectorCat R n v) ⟶ ⟨u₀.map Prod.snd⟩) (hf : IsFlippable f)
    (heT : IsEquivariant v (fun x => T !x) (mat f))
    (heT' : IsEquivariant v (fun x => T' !x) (mat f))
    (hrel : IsLocalRelation ε D P₀ P₁ f) : IsLocalImage ε T T' D P₀ P₁ f := by
  obtain ⟨lo, hi, hlo, hhi, hsplit⟩ := exists_endSplit isPreconnected_boundary_halfPlane
    ![P₀, P₁] ![u₀, u₁] hD
    (by
      intro i j
      fin_cases i <;> fin_cases j
      exacts [⟨rfl, rfl, fun _ => rfl⟩, hag, ⟨hag.1.symm, hag.2.1.symm, fun k => (hag.2.2 k).symm⟩,
        ⟨rfl, rfl, fun _ => rfl⟩])
    (a := a) (b := b)
    (by intro i; fin_cases i; exacts [fun x hx => (hin₀ x hx).1, fun x hx => (hin₁ x hx).1])
    (by intro i; fin_cases i; exacts [hout₀, hout₁])
    (by intro i; fin_cases i; exacts [hl₀, hl₁])
  have hs₀ : IsEndWord P₀ (.tensor lo (.tensor u₀ hi)) := hsplit 0
  have hs₁ : IsEndWord P₁ (.tensor lo (.tensor u₁ hi)) := hsplit 1
  have hpt : ∀ x ∈ (Word.tensor lo (.tensor u₀ hi)).leaves, x.1.1.1 1 ≠ 0 ∧ x.1.1.1 1 ≠ -1 ∧
      |x.1.2 - bandValue (x.1.1.1 1)| < Real.pi / 2 := fun x hx =>
    hb₀ _ (hs₀.mem_carrier hx).1 ((mem_boundary_iff _).1 (hs₀.mem_carrier hx).2)
  obtain ⟨hpl, hpr, -⟩ := List.pairwise_append.1 hs₀.1
  obtain ⟨-, hph, -⟩ := List.pairwise_append.1 hpr
  obtain ⟨la, lb, lc, hle, hla, hlb, hlc⟩ := exists_bandSplit hpl fun x hx =>
    hpt x (List.mem_append_left _ hx)
  obtain ⟨ra, rb, rc, hre, hra, hrb, hrc⟩ := exists_bandSplit hph fun x hx =>
    hpt x (List.mem_append_right _ (List.mem_append_right _ hx))
  have hpi := Real.pi_pos
  have hlband : ∀ x ∈ lo.leaves, bandValue (x.1.1.1 1) ≤ bandValue t₀ := fun x hx =>
    bandValue_le_of_lt (hpt x (List.mem_append_left _ hx)).2.2 ((hlo x hx).2.trans ha)
  have hrband : ∀ x ∈ hi.leaves, bandValue t₀ ≤ bandValue (x.1.1.1 1) := fun x hx =>
    le_bandValue_of_lt (hpt x (List.mem_append_right _ (List.mem_append_right _ hx))).2.2
      (hb.trans (hhi x hx).2)
  have hu : ∀ (u : Word ((EuclideanHalfSpace 2 × ℝ) × Bool))
      (P : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n),
      IsEndWord P (.tensor lo (.tensor u hi)) → IsBanded P → ∀ x ∈ u.leaves,
      x.1.1.1 1 ≠ 0 ∧ x.1.1.1 1 ≠ -1 := fun u P h hP x hx => by
    have hm := h.mem_carrier (List.mem_append_right _ (List.mem_append_left _ hx))
    obtain ⟨h0, h1, -⟩ := hP _ hm.1 ((mem_boundary_iff _).1 hm.2)
    exact ⟨h0, h1⟩
  have hout : ∀ x, x ∈ lo.leaves ∨ x ∈ hi.leaves → x.1 ∉ D := fun x hx =>
    hx.elim (fun h => (hlo x h).1) fun h => (hhi x h).1
  have hlm : ∀ x ∈ la ++ (lb ++ lc), x ∈ lo.leaves := fun x hx => hle.symm ▸ hx
  have hrm : ∀ x ∈ ra ++ (rb ++ rc), x ∈ hi.leaves := fun x hx => hre.symm ▸ hx
  have hv₀ : ∀ {t : ℝ}, t < -1 → bandValue t = -Real.pi := fun h => by simp [bandValue, h]
  have hv₁ : ∀ {t : ℝ}, -1 < t ∧ t < 0 → bandValue t = 0 := fun h => by
    simp [bandValue, h.2, h.1.not_gt]
  have hv₂ : ∀ {t : ℝ}, 0 < t → bandValue t = Real.pi := fun h => by
    simp [bandValue, h.not_gt, (show ¬_ < (-1 : ℝ) by linarith)]
  have nil : ∀ {l : List ((EuclideanHalfSpace 2 × ℝ) × Bool)} {c : ℝ},
      (∀ x ∈ l, bandValue (x.1.1.1 1) = c ∧ bandValue (x.1.1.1 1) ≠ c) → l = [] := fun h =>
    List.eq_nil_iff_forall_not_mem.2 fun x hx => (h x hx).2 (h x hx).1
  have hall : ∀ (u : Word ((EuclideanHalfSpace 2 × ℝ) × Bool))
      (P : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n),
      IsEndWord P (.tensor lo (.tensor u hi)) →
      ∀ {L : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)},
      L.leaves = la ++ (lb ++ lc) ++ (u.leaves ++ (ra ++ (rb ++ rc))) → IsEndWord P L :=
    fun u P h L hL => h.of_leaves_eq (by simp [Word.leaves, hL, hle, hre])
  have hD' : ∀ {l r M C : List ((EuclideanHalfSpace 2 × ℝ) × Bool)},
      (∀ x ∈ l ++ r ++ (M ++ C), x ∈ la ++ (lb ++ lc) ∨ x ∈ ra ++ (rb ++ rc)) →
      ∀ x ∈ (Word.ofList l).leaves ++ (Word.ofList r).leaves ++
        ((Word.ofList M).leaves ++ (Word.ofList C).leaves), x.1 ∉ D := fun h x hx => by
    simp only [Word.leaves_ofList] at hx
    exact hout x ((h x hx).imp (hlm x) (hrm x))
  by_cases ht : t₀ < -1
  · have hc : bandValue t₀ = -Real.pi := hv₀ ht
    obtain rfl : lb = [] := nil (c := 0) fun x hx => ⟨hv₁ (hlb x hx), fun h => by
      linarith [hlband x (hlm x (by simp [hx]))]⟩
    obtain rfl : lc = [] := nil (c := Real.pi) fun x hx => ⟨hv₂ (hlc x hx), fun h => by
      linarith [hlband x (hlm x (by simp [hx]))]⟩
    have hw : ∀ u P, IsEndWord P (.tensor lo (.tensor u hi)) → IsBanded P →
        (∀ x ∈ u.leaves, bandValue (x.1.1.1 1) = bandValue t₀) →
        IsBandWord P (.tensor (.ofList la) (.tensor u (.ofList ra))) (.ofList rb)
          (.ofList rc) := fun u P hP hPb hub => by
      refine ⟨hall u P hP (by simp [Word.leaves, Word.leaves_ofList]), fun x hx => ?_, ?_, ?_⟩
      · simp only [Word.leaves, Word.leaves_ofList, List.mem_append] at hx
        rcases hx with hx | hx | hx
        exacts [hla x hx, by
          by_contra hge
          have := hub x hx
          rw [hc, bandValue, if_neg hge] at this
          split_ifs at this <;> linarith, hra x hx]
      all_goals simp only [Word.leaves_ofList]; assumption
    exact IsTriangleImage.eq_sum_first hε f hf heT (hw u₀ P₀ hs₀ hb₀ fun x hx => (hin₀ x hx).2)
      (hw u₁ P₁ hs₁ hb₁ fun x hx => (hin₁ x hx).2) hb₁ hl₀.1 hl₀.2.1
      (hD' fun x hx => by simp only [List.mem_append] at hx ⊢; tauto) hrel
  by_cases ht' : t₀ < 0
  · have hc : bandValue t₀ = 0 := by simp [bandValue, ht, ht']
    obtain rfl : lc = [] := nil (c := Real.pi) fun x hx => ⟨hv₂ (hlc x hx), fun h => by
      linarith [hlband x (hlm x (by simp [hx]))]⟩
    obtain rfl : ra = [] := nil (c := -Real.pi) fun x hx => ⟨hv₀ (hra x hx), fun h => by
      linarith [hrband x (hrm x (by simp [hx]))]⟩
    have hw : ∀ u P, IsEndWord P (.tensor lo (.tensor u hi)) → IsBanded P →
        (∀ x ∈ u.leaves, bandValue (x.1.1.1 1) = bandValue t₀) →
        IsBandWord P (.ofList la) (.tensor (.ofList lb) (.tensor u (.ofList rb))) (.ofList rc) :=
      fun u P hP hPb hub => by
      refine ⟨hall u P hP (by simp [Word.leaves, Word.leaves_ofList]), ?_, fun x hx => ?_, ?_⟩
      · simpa only [Word.leaves_ofList] using hla
      · simp only [Word.leaves, Word.leaves_ofList, List.mem_append] at hx
        rcases hx with hx | hx | hx
        exacts [hlb x hx, by
          have := hub x hx
          rw [hc, bandValue] at this
          split_ifs at this with h₁ h₂
          · linarith
          · exact ⟨lt_of_le_of_ne (not_lt.1 h₁) (hu u P hP hPb x hx).2.symm, h₂⟩
          · linarith, hrb x hx]
      · simpa only [Word.leaves_ofList] using hrc
    exact IsTriangleImage.eq_sum_middle hε f (hw u₀ P₀ hs₀ hb₀ fun x hx => (hin₀ x hx).2)
      (hw u₁ P₁ hs₁ hb₁ fun x hx => (hin₁ x hx).2) hb₁ hl₀.1 hl₀.2.1
      (hD' fun x hx => by simp only [List.mem_append] at hx ⊢; tauto) hrel
  · have hc : bandValue t₀ = Real.pi := by simp [bandValue, ht, ht']
    obtain rfl : ra = [] := nil (c := -Real.pi) fun x hx => ⟨hv₀ (hra x hx), fun h => by
      linarith [hrband x (hrm x (by simp [hx]))]⟩
    obtain rfl : rb = [] := nil (c := 0) fun x hx => ⟨hv₁ (hrb x hx), fun h => by
      linarith [hrband x (hrm x (by simp [hx]))]⟩
    have hw : ∀ u P, IsEndWord P (.tensor lo (.tensor u hi)) → IsBanded P →
        (∀ x ∈ u.leaves, bandValue (x.1.1.1 1) = bandValue t₀) →
        IsBandWord P (.ofList la) (.ofList lb) (.tensor (.ofList lc) (.tensor u (.ofList rc))) :=
      fun u P hP hPb hub => by
      refine ⟨hall u P hP (by simp [Word.leaves, Word.leaves_ofList]), ?_, ?_, fun x hx => ?_⟩
      · simpa only [Word.leaves_ofList] using hla
      · simpa only [Word.leaves_ofList] using hlb
      · simp only [Word.leaves, Word.leaves_ofList, List.mem_append] at hx
        rcases hx with hx | hx | hx
        exacts [hlc x hx, by
          have := hub x hx
          rw [hc, bandValue] at this
          split_ifs at this with h₁ h₂
          · linarith
          · linarith
          · exact lt_of_le_of_ne (not_lt.1 h₂) (hu u P hP hPb x hx).1.symm, hrc x hx]
    exact IsTriangleImage.eq_sum_last hε f hf heT' (hw u₀ P₀ hs₀ hb₀ fun x hx => (hin₀ x hx).2)
      (hw u₁ P₁ hs₁ hb₁ fun x hx => (hin₁ x hx).2) hb₁ hl₀.1 hl₀.2.1
      (hD' fun x hx => by simp only [List.mem_append] at hx ⊢; tauto) hrel

end Skein.SLnTriangle
