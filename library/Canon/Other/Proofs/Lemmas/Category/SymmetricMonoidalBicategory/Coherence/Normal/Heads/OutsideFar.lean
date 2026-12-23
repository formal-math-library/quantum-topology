import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.ExchangeMoves
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.EvPath
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.OutsideAt

/-!
# Interchange of two removals at pairs reaching outside

Two removals commute compatibly with reduction from every normal form where a letter of the first
pair is paired with a letter behind both. The partner is brought next to them by exchanges, which
commute with removals.

## Main results

* `PairNormal.compatibleAt_natEv_ev_outsideSnd`, `PairNormal.compatibleAt_natEv_ev_outsideFst`:
  interchange at pairs reaching outside.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}
  {φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

namespace PairNormal

/-- A cell compatible at a normal form is compatible there in front of a path. -/
theorem CompatibleAt.append (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    {L L' L'' : List O} {N : PairNormal a b L} {p q : Layers (ElbowLayer a b) L L'}
    {κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)}
    (h : CompatibleAt φ N κ) (r : Layers (ElbowLayer a b) L' L'') :
    CompatibleAt φ N (p := p.append r) (q := q.append r)
      (p.evalAppend obj (ElbowLayer.eval obj e c) r ≪≫ whiskerRightIso κ _ ≪≫
        (q.evalAppend obj (ElbowLayer.eval obj e c) r).symm) := by
  obtain ⟨K, θ, hp⟩ := Reduces.exists_of_ne (e := e) (c := c) (φ := φ) hab N p
  obtain ⟨K', θ', hq⟩ := Reduces.exists_of_ne (e := e) (c := c) (φ := φ) hab N q
  obtain ⟨K₁, η, hr⟩ := Reduces.exists_of_ne (e := e) (c := c) (φ := φ) hab K r
  obtain ⟨K₂, η', hr'⟩ := Reduces.exists_of_ne (e := e) (c := c) (φ := φ) hab K' r
  refine compatibleAt_of_exists H hφ (Related.refl N) (Reduces.append hp hr)
    (Reduces.append hq hr') ?_
  convert Reduces.related H hφ (h hp hq) hr hr' using 1
  exact conj_whisker _ _ κ θ θ' η η'

/-- The interchange with a single layer is the interchange with its path. -/
theorem evHeadPathIso_single (d : ElbowIsos obj a b e c) {L L' : List O}
    (f : Layer (ElbowLayer a b) L L') :
    evHeadPathIso obj e c (.single f) = (ElbowMove.natEv f).eval d := by
  have hb := compTensorLeft_comp_id (obj b) (f.eval obj (ElbowLayer.eval obj e c))
  have ha := compTensorLeft_comp_id (obj a)
    (tensorHom (𝟙 (obj b)) (f.eval obj (ElbowLayer.eval obj e c)))
  have hn := evHeadNat_natural e (ρ_ (f.eval obj (ElbowLayer.eval obj e c))).inv
  simp only [BicatSquare.IsNatural] at hn
  have hT : (((Layers.single f).lift b).evalLift obj (ElbowLayer.eval obj e c) a).hom ≫
      tensorHom₂ (𝟙 (𝟙 (obj a)))
        ((Layers.single f).evalLift obj (ElbowLayer.eval obj e c) b).hom =
      (ρ_ _).hom ≫ tensorHom₂ (𝟙 (𝟙 (obj a)))
        (tensorHom₂ (𝟙 (𝟙 (obj b))) (ρ_ (f.eval obj (ElbowLayer.eval obj e c))).inv) := by
    have hb' : ((Layers.single f).evalLift obj (ElbowLayer.eval obj e c) b).hom =
        (ρ_ _).hom ≫
          tensorHom₂ (𝟙 (𝟙 (obj b))) (ρ_ (f.eval obj (ElbowLayer.eval obj e c))).inv := by
      rw [← hb, Category.assoc, Category.assoc, ← HomFunctor.tensorHom₂_comp, Iso.hom_inv_id,
        Category.comp_id, HomFunctor.tensorHom₂_id, Category.comp_id]
      rfl
    rw [hb', ← ha, Category.assoc, Category.assoc, ← HomFunctor.tensorHom₂_comp, Category.comp_id]
    exact Category.assoc _ _ _
  ext
  simp only [evHeadPathIso, ElbowMove.eval, Layers.evalAppend, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  erw [hT]
  rw [comp_whiskerRight]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc]
  erw [hn]
  dsimp [Layers.eval]
  bicategory

/-- The interchange with a path is compatible where those with its layers are. -/
theorem compatibleAt_evHeadPathIso_cons (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b) {d : ElbowIsos obj a b e c} {L L' L'' : List O}
    {N : PairNormal a b (a :: b :: L)} {K : PairNormal a b (a :: b :: L')}
    {f : Layer (ElbowLayer a b) L L'} {p : Layers (ElbowLayer a b) L' L''}
    {η : N.eval obj e c ≫ (Layer.cons a (Layer.cons b f)).eval obj (ElbowLayer.eval obj e c) ≅
      K.eval obj e c}
    (hf : Steps φ N (.cons a (.cons b f)) K η)
    (h : CompatibleAt φ N ((ElbowMove.natEv f).eval d))
    (h' : CompatibleAt φ K (evHeadPathIso obj e c p)) :
    CompatibleAt φ N (evHeadPathIso obj e c (.cons f p)) := by
  rw [evHeadPathIso_cons d]
  exact CompatibleAt.trans hab (CompatibleAt.prepend H hφ hab hf h')
    (CompatibleAt.append H hφ hab h p)

/-- The interchange with a path moves along robust cells between paths. -/
theorem compatibleAt_evHeadPathIso_congr (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b) {L L' : List O} {N : PairNormal a b (a :: b :: L)}
    {p q : Layers (ElbowLayer a b) L L'}
    {κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)}
    (hκ : IsRobust φ κ) (h : CompatibleAt φ N (evHeadPathIso obj e c p)) :
    CompatibleAt φ N (evHeadPathIso obj e c q) := by
  have h₁ := IsRobust.append H hφ hab ((hκ.lift b).lift a) (.single (.of (.ev L')))
  have h₂ := IsRobust.prepend H hφ hab (.of (.ev L)) hκ
  convert CompatibleAt.trans hab
    (CompatibleAt.symm H (compatible_iff.1 (IsRobust.compatible h₁) N))
    (CompatibleAt.trans hab h (compatible_iff.1 (IsRobust.compatible h₂) N)) using 1
  rw [← evHeadPathIso_natural κ]
  ext
  simp

variable {L : List O}

/-- A letter brought next to a removed pair from just behind it. -/
theorem isRobust_bringMove (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    {d : ElbowIsos obj a b e c} (hR : RobustMoves φ d) (x : O) (L : List O) :
    IsRobust φ ((ElbowMove.trans
      (.prepend (.cons a (.swap b x L))
        (.prepend (.swap a x (b :: L)) (.symm (.slideEv x L))))
      (.trans
        (.prepend (.cons a (.swap b x L))
          (.append (.ofMove (.involution a x (b :: L)))
            (.cons (.cons a (.swap x b L)) (.single (.of (.ev (x :: L)))))))
        (.append (.lift a (.ofMove (.involution b x L))) (.single (.of (.ev (x :: L))))))).eval d)
            :=
  ((((hR.slideEv x L).moveSymm H).movePrepend H hφ hab _).movePrepend H hφ hab _).moveTrans hab
    ((((hR.ofMove _).moveAppend H hφ hab _).movePrepend H hφ hab _).moveTrans hab
      (((hR.ofMove _).moveLift a).moveAppend H hφ hab _))

/-- Two removals interchange compatibly if the interchange with the removal behind one letter does
after that letter is brought next to the pairs. -/
theorem compatibleAt_natEv_ev_bring (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    {d : ElbowIsos obj a b e c} (hR : RobustMoves φ d) {x : O}
    (N : PairNormal a b (a :: b :: a :: b :: x :: L))
    (h : CompatibleAt φ ((N.appendWord (.lift a (.lift b (.lift a (.swap b x L))))).appendWord
        (.lift a (.lift b (.swap a x (b :: L)))))
      ((ElbowMove.natEv (.cons x (.of (.ev L)))).eval d)) :
    CompatibleAt φ N ((ElbowMove.natEv (.of (.ev (x :: L)))).eval d) := by
  rw [← evHeadPathIso_single]
  refine compatibleAt_evHeadPathIso_congr H hφ hab (isRobust_bringMove H hφ hab hR x L) ?_
  refine compatibleAt_evHeadPathIso_cons H hφ hab (.mk (.word _ _))
    (compatible_iff.1 (IsRobust.compatible
        (hR.natEv (IsExchangeLayer.cons (obj := obj) (e := e) (c := c) a (.swap b x L)))) _) ?_
  refine compatibleAt_evHeadPathIso_cons H hφ hab (.mk (.word _ _))
    (compatible_iff.1 (IsRobust.compatible (hR.natEv (IsExchangeLayer.swap a x (b :: L)))) _) ?_
  rw [evHeadPathIso_single d]
  exact h

/-- An exchange moves a letter one place forward and is undone by another. -/
theorem exists_exchange (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    {d : ElbowIsos obj a b e c} :
    ∀ (j : ℕ) (K : List O) {x : O}, K[j + 1]? = some x →
    ∃ (K' : List O) (f : Layer (ElbowLayer a b) K K') (v : SwapWord K K')
      (ι : v.eval obj ≅ f.eval obj (ElbowLayer.eval obj e c)) (g : Layer (ElbowLayer a b) K' K)
      (v' : SwapWord K' K) (ι' : v'.eval obj ≅ g.eval obj (ElbowLayer.eval obj e c))
      (m : ElbowMove a b (.cons f (.single g)) (.nil K)),
      IsExchangeLayer obj e c f v ι ∧ IsExchangeLayer obj e c g v' ι' ∧ IsRobust φ (m.eval d) ∧
        K'[j]? = some x ∧ v.position (j + 1) = j
  | 0, [], _, h => by simp at h
  | 0, [_], _, h => by simp at h
  | 0, y :: z :: K, x, h =>
    ⟨z :: y :: K, .swap y z K, .swap y z K, _, .swap z y K, .swap z y K, _,
      .ofMove (.involution y z K), .swap y z K, .swap z y K, isRobust_involution H hφ y z K,
      by simpa using h,
      by simp [SwapWord.position]⟩
  | j + 1, [], _, h => by simp at h
  | j + 1, y :: K, x, h => by
    obtain ⟨K', f, v, ι, g, v', ι', m, hf, hg, hm, hK, hv⟩ :=
      exists_exchange H hφ (d := d) j K (x := x) (by simpa using h)
    exact ⟨y :: K', .cons y f, .lift y v, _, .cons y g, .lift y v', _, .lift y m, hf.cons y,
      hg.cons y, hm.moveLift y, by simpa using hK, by simp [SwapWord.position, hv]⟩

/-- A word behind two crossed pairs is a word behind the crossing. -/
theorem related_crossed_appendWord (n : ℕ) (P : List Unit) {S S' : List O}
    (r : SwapWord (a :: b :: pairList a b P) S) (u : SwapWord S S') :
    ∃ ρ, Related obj e c ((crossed n P r).appendWord (.lift a (.lift b u)))
      (crossed n P (.comp r u)) ρ :=
  ⟨_, .mk (.refl n) (.id (() :: () :: P))
    (SwapMove.trans
      (SwapMove.leftUnit (SwapWord.comp (pairCross a b (pairList a b P))
        (.lift a (.lift b (.comp r u)))))
      (.trans
        (.whiskerLeft _ (.trans (.lift a (.symm (.liftComp b r u))) (.symm (.liftComp a _ _))))
        (.symm (.assoc _ _ _))))⟩

/-- Two removals interchange compatibly where a letter of the first pair has its partner behind
both, provided this holds where that partner is just behind them. -/
theorem compatibleAt_natEv_ev_of_zero (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b) {d : ElbowIsos obj a b e c} (hR : RobustMoves φ d) (k : ℕ)
    (h₀ : ∀ (K : List O) (n : ℕ) (P : List Unit)
      (r : SwapWord (a :: b :: pairList a b P) (a :: b :: K)), r.position k = 2 →
      CompatibleAt φ (crossed n P r) ((ElbowMove.natEv (.of (.ev K))).eval d)) :
    ∀ (j : ℕ) (K : List O) (n : ℕ) (P : List Unit)
      (r : SwapWord (a :: b :: pairList a b P) (a :: b :: K)) (x : O),
      K[j]? = some x → r.position k = j + 2 →
      CompatibleAt φ (crossed n P r) ((ElbowMove.natEv (.of (.ev K))).eval d)
  | 0, K, n, P, r, _, _, hr => h₀ K n P r hr
  | j + 1, K, n, P, r, x, hK, hr => by
    obtain ⟨K', f, v, ι, g, v', ι', m, hf, hg, hm, hK', hv⟩ :=
      exists_exchange H hφ (d := d) j K hK
    have hf' := (hf.cons b).cons a
    have hη := ((((hR.natEv hf).moveAppend H hφ hab (.single g)).moveTrans hab
      (hm.movePrepend H hφ hab (.of (.ev K)))))
    rw [← evHeadPathIso_single]
    refine compatibleAt_evHeadPathIso_congr H hφ hab hη ?_
    refine compatibleAt_evHeadPathIso_cons H hφ hab (((hf'.cons b).cons a).steps _)
      (compatible_iff.1 (IsRobust.compatible (hR.natEv hf')) _) ?_
    obtain ⟨ρ, hρ⟩ := related_crossed_appendWord (e := e) (c := c) n P r (.lift a (.lift b v))
    have ih := compatibleAt_natEv_ev_of_zero H hφ hab hR k h₀ j K' n P
      (.comp r (.lift a (.lift b v))) x hK' (by simp [SwapWord.position, hr, hv])
    obtain ⟨N₂, θ₂, hs⟩ := Steps.exists_of_ne (e := e) (c := c) (φ := φ) hab
      ((crossed n P r).appendWord (.lift a (.lift b (.lift a (.lift b v)))))
      (Layer.cons a (Layer.cons b (Layer.of (ElbowLayer.ev K'))))
    refine compatibleAt_evHeadPathIso_cons H hφ hab hs (CompatibleAt.of_related H hφ hab hρ ih) ?_
    rw [evHeadPathIso_single d]
    exact compatible_iff.1 (IsRobust.compatible (hR.natEv hg)) _

/-- Two removals interchange compatibly where the partner of the first letter is behind both. -/
theorem compatibleAt_natEv_ev_outsideSnd (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b) (hR : RobustMoves φ (ElbowIsos.ofCusps φ' φ)) {K : List O} (n : ℕ)
    (P : List Unit) (r : SwapWord (a :: b :: pairList a b P) (a :: b :: K)) {j : ℕ}
    (hr : r.position 1 = j + 2) :
    CompatibleAt φ (crossed n P r)
      ((ElbowMove.natEv (.of (.ev K))).eval (ElbowIsos.ofCusps φ' φ)) := by
  refine compatibleAt_natEv_ev_of_zero H hφ hab hR 1 ?_ j K n P r b ?_ hr
  · intro K n P r hr
    have hK := r.getElem?_position 1
    rw [hr] at hK
    obtain ⟨K₀, rfl⟩ : ∃ K₀, K = b :: K₀ := by
      cases K with
      | nil => simp at hK
      | cons y K₀ => exact ⟨K₀, by simpa using hK⟩
    refine compatibleAt_natEv_ev_bring H hφ hab hR _ ?_
    obtain ⟨ρ₁, h₁⟩ := related_crossed_appendWord (e := e) (c := c) n P r
      (.lift a (.swap b b K₀))
    obtain ⟨ρ₂, h₂⟩ := related_crossed_appendWord (e := e) (c := c) n P
      (.comp r (.lift a (.swap b b K₀))) (.swap a b (b :: K₀))
    exact CompatibleAt.of_related H hφ hab ((h₁.appendWord _).trans h₂)
      (compatibleAt_natEv_outsideSnd H hφ hab hR _ n P _
        (by simp [SwapWord.position, hr, Equiv.swap_apply_def]))
  · simpa [hr] using r.getElem?_position 1

/-- Two removals interchange compatibly where the partner of the second letter is behind both. -/
theorem compatibleAt_natEv_ev_outsideFst (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b) (hR : RobustMoves φ (ElbowIsos.ofCusps φ' φ)) {K : List O} (n : ℕ)
    (P : List Unit) (r : SwapWord (a :: b :: pairList a b P) (a :: b :: K)) {j : ℕ}
    (hr : r.position 0 = j + 2) :
    CompatibleAt φ (crossed n P r)
      ((ElbowMove.natEv (.of (.ev K))).eval (ElbowIsos.ofCusps φ' φ)) := by
  refine compatibleAt_natEv_ev_of_zero H hφ hab hR 0 ?_ j K n P r a ?_ hr
  · intro K n P r hr
    have hK := r.getElem?_position 0
    rw [hr] at hK
    obtain ⟨K₀, rfl⟩ : ∃ K₀, K = a :: K₀ := by
      cases K with
      | nil => simp at hK
      | cons y K₀ => exact ⟨K₀, by simpa using hK⟩
    refine compatibleAt_natEv_ev_bring H hφ hab hR _ ?_
    obtain ⟨ρ₁, h₁⟩ := related_crossed_appendWord (e := e) (c := c) n P r
      (.lift a (.swap b a K₀))
    obtain ⟨ρ₂, h₂⟩ := related_crossed_appendWord (e := e) (c := c) n P
      (.comp r (.lift a (.swap b a K₀))) (.swap a a (b :: K₀))
    exact CompatibleAt.of_related H hφ hab ((h₁.appendWord _).trans h₂)
      (compatibleAt_natEv_outsideFst H hφ hab hR _ n P _
        (by simp [SwapWord.position, hr, Equiv.swap_apply_def]))
  · simpa [hr] using r.getElem?_position 0

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
