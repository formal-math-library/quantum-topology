import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RefinementExistence

/-!
# Paths of spatial refinements

Any two refinements of the same diagram in a dimension above the length of its chains are the
ends of a continuous path of refinements: the families of boxes along the path are chosen by
induction on the length of chains, one more parameter being available because the boxes are
highly connected. In particular this holds for refinements of cube functors above the dimension
of the cube.
-/

universe v u

namespace Canon

namespace LinkHomology

open CategoryTheory
open scoped unitInterval
open Set

variable {C : Type u} [Category.{v} C] {F : BurnsideFunctor C} {k : ℕ}

/-- The families of boxes of a refinement, indexed by all their data. -/
def BurnsideFunctor.SpatialRefinement.toFamily {hC : HasNoIdentityComposites C}
    (r : F.SpatialRefinement hC k) : ChainFamily F k :=
  fun _ _ _ _ c => r.boxes c

/-- The families of boxes of a refinement are coherent on chains of every length. -/
theorem BurnsideFunctor.SpatialRefinement.isCoherentBelow_toFamily
    {hC : HasNoIdentityComposites C} (r : F.SpatialRefinement hC k) (M : ℕ) :
    r.toFamily.IsCoherentBelow M := by
  refine ⟨fun u w f m c i t _ ht => BoxSpace.ext (funext (r.boxes_one c i t ht)),
    fun u w f m c i t _ ht => BoxSpace.ext (funext fun a => ?_)⟩
  obtain ⟨⟨⟨b, a⟩, hab⟩, rfl⟩ := (F.comp (c.above_below i)).surjective a
  rw [F.compBoxes_box_comp]
  exact r.boxes_zero c i t ht a b hab

/-- A family of chain families depending continuously on a parameter. -/
def IsBoxPath (b : I → ChainFamily F k) : Prop :=
  ∀ (u w : C) (f : u ⟶ w) (m : ℕ) (c : MorphismChain f m),
    Continuous fun q : I × (Fin m → I) => b q.1 u w f m c q.2

namespace ChainFamily

variable {u w : C} {f : u ⟶ w} {M : ℕ} (c : MorphismChain f M)

/-- A family that is coherent one step further has on the faces the prescribed values. -/
theorem apply_eq_face {b : ChainFamily F k} (hb : b.IsCoherentBelow (M + 1)) (i : Fin M) (e : Bool)
    (t : Fin M → I) (ht : t i = if e then 1 else 0) : b u w f M c t = face b c i e t := by
  cases e
  · exact hb.2 u w f M c i t (Nat.lt_succ_self M) (by simpa using ht)
  · obtain ⟨a, rfl⟩ : ∃ a, M = a + 1 := ⟨M - 1, (Nat.sub_add_cancel i.pos).symm⟩
    refine (hb.1 u w f a c i t (Nat.lt_succ_self _) (by simpa using ht)).trans ?_
    refine (onSub_congr b c rfl (fun q => ?_) _ _ t).symm
    simp only [skip, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> simp at * <;> omega

/-- A face of a path of box families is continuous. -/
theorem continuous_face_path {b : I → ChainFamily F k} (hb : IsBoxPath b) (i : Fin M) :
    ∀ e, Continuous fun q : I × (Fin M → I) => face (b q.1) c i e q.2 := by
  have hsub : ∀ {a : ℕ} (φ : Fin a → Fin M),
      Continuous fun q : I × (Fin M → I) => (q.1, q.2 ∘ φ) := fun φ =>
    continuous_fst.prodMk ((continuous_pi fun _ => continuous_apply _).comp continuous_snd)
  rintro (_ | _)
  · exact F.continuous_compBoxes _
      ((hb u (c.obj i) _ _ (c.restrictBefore i (below' i) (strictMono_below' i)
        (below'_lt i))).comp (hsub (below' i)))
      ((hb (c.obj i) w _ _ (c.restrictAfter i (above' i) (strictMono_above' i)
        (lt_above' i))).comp (hsub (above' i)))
  · exact (hb u w f (M - 1) (c.restrict (skip i) (strictMono_skip i))).comp (hsub (skip i))

/-- A path that is coherent below `M` extends over the cube of times of a chain of length `M`,
with the two given ends. -/
theorem exists_path_extension {b : I → ChainFamily F k} (hb : ∀ s, (b s).IsCoherentBelow M)
    (hc' : IsBoxPath b) {b₀ b₁ : ChainFamily F k} (hb₀ : b₀.IsCoherentBelow (M + 1))
    (hb₁ : b₁.IsCoherentBelow (M + 1)) (h₀ : b 0 = b₀) (h₁ : b 1 = b₁) (hM : M + 1 < k) :
    ∃ g : C(I × (Fin M → I), BoxSpace k (F.src : F.hom f → F.obj u)),
      (∀ t, g (0, t) = b₀ u w f M c t) ∧ (∀ t, g (1, t) = b₁ u w f M c t) ∧
      ∀ (i : Fin M) (e : Bool) (s : I) (t : Fin M → I),
        (t i = if e then 1 else 0) → g (s, t) = face (b s) c i e t := by
  classical
  let head : (Fin (M + 1) → I) → I := fun x => x 0
  let tail : (Fin (M + 1) → I) → (Fin M → I) := fun x => x ∘ Fin.succ
  have htail : Continuous tail := continuous_pi fun _ => continuous_apply _
  let S : Bool ⊕ (Fin M × Bool) → Set (Fin (M + 1) → I) :=
    Sum.elim (fun e => {x | head x = if e then 1 else 0})
      fun q => {x | tail x q.1 = if q.2 then 1 else 0}
  let v : Bool ⊕ (Fin M × Bool) →
      (Fin (M + 1) → I) → BoxSpace k (F.src : F.hom f → F.obj u) :=
    Sum.elim (fun e x => (if e then b₁ else b₀) u w f M c (tail x))
      fun q x => face (b (head x)) c q.1 q.2 (tail x)
  have hS : ∀ q, IsClosed (S q) := by
    rintro (e | q)
    · exact isClosed_eq (continuous_apply _) continuous_const
    · exact isClosed_eq ((continuous_apply _).comp htail) continuous_const
  have hv : ∀ q, Continuous (v q) := by
    rintro (e | q)
    · exact ((if e then b₁ else b₀) u w f M c).continuous.comp htail
    · exact (continuous_face_path c hc' q.1 q.2).comp
        (((continuous_apply 0).prodMk htail) : Continuous fun x => (head x, tail x))
  have hend : ∀ (i : Fin M) (e e' : Bool) (x : Fin (M + 1) → I),
      head x = (if e then 1 else 0) → (tail x i = if e' then 1 else 0) →
        v (.inl e) x = v (.inr (i, e')) x := by
    intro i e e' x hx hi
    cases e <;> simp only [Bool.false_eq_true, if_false, if_true] at hx <;>
      simp only [v, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, if_false, if_true, hx, h₀, h₁]
    · exact apply_eq_face c hb₀ i e' _ hi
    · exact apply_eq_face c hb₁ i e' _ hi
  have hagree : ∀ q q' x, x ∈ S q → x ∈ S q' → v q x = v q' x := by
    rintro (e | ⟨i, e⟩) (e' | ⟨j, e'⟩) x hx hx'
    · cases e <;> cases e' <;> first | rfl | exact absurd (hx.symm.trans hx') (by simp)
    · exact hend j e e' x hx hx'
    · exact (hend i e' e x hx' hx).symm
    · exact face_eq c (hb _) hx hx'
  let K := ⋃ q, S q
  let g : K → BoxSpace k (F.src : F.hom f → F.obj u) := fun x =>
    v (mem_iUnion.1 x.2).choose x
  have hg : ∀ (x : K) q, x.1 ∈ S q → g x = v q x := fun x q h =>
    hagree _ q x.1 (mem_iUnion.1 x.2).choose_spec h
  have hgc : Continuous g := by
    refine (locallyFinite_of_finite fun q => (Subtype.val ⁻¹' S q : Set K)).continuous
      (eq_univ_of_forall fun x => ?_) (fun q => (hS q).preimage continuous_subtype_val) fun q => ?_
    · obtain ⟨q, hq⟩ := mem_iUnion.1 x.2
      exact mem_iUnion.2 ⟨q, hq⟩
    · exact ((hv q).comp continuous_subtype_val).continuousOn.congr fun x hx => hg x q hx
  obtain ⟨g', hg'⟩ := exists_boxSpace_extension hM (isClosed_iUnion_of_finite hS) ⟨g, hgc⟩
  have hgv : ∀ q x, x ∈ S q → g' x = v q x := fun q x hx =>
    (hg' ⟨x, mem_iUnion.2 ⟨q, hx⟩⟩).trans (hg _ q hx)
  refine ⟨⟨fun q => g' (Fin.cons q.1 q.2), g'.continuous.comp (continuous_pi fun j => ?_)⟩,
    fun t => ?_, fun t => ?_, fun i e s t h => ?_⟩
  · cases j using Fin.cases <;> simp <;> fun_prop
  · refine (hgv (.inl false) _ ?_).trans ?_ <;> simp [S, v, head, tail, Function.comp_def]
  · refine (hgv (.inl true) _ ?_).trans ?_ <;> simp [S, v, head, tail, Function.comp_def]
  · refine (hgv (.inr (i, e)) _ ?_).trans ?_ <;> simp [S, v, head, tail, Function.comp_def, h]

/-- A path coherent below `M` can be changed on chains of length `M` so as to be coherent one
step further, keeping its ends. -/
theorem exists_path_step {b : I → ChainFamily F k} (hb : ∀ s, (b s).IsCoherentBelow M)
    (hc' : IsBoxPath b) {b₀ b₁ : ChainFamily F k} (hb₀ : b₀.IsCoherentBelow (M + 1))
    (hb₁ : b₁.IsCoherentBelow (M + 1)) (h₀ : b 0 = b₀) (h₁ : b 1 = b₁) (hM : M + 1 < k) :
    ∃ b' : I → ChainFamily F k, IsBoxPath b' ∧ b' 0 = b₀ ∧ b' 1 = b₁ ∧
      ∀ s, (b' s).IsCoherentBelow (M + 1) := by
  classical
  choose g hg₀ hg₁ hg using fun (u w : C) (f : u ⟶ w) (c : MorphismChain f M) =>
    exists_path_extension c hb hc' hb₀ hb₁ h₀ h₁ hM
  let b' : I → ChainFamily F k := fun s u w f m c =>
    if h : m = M then by
      subst h; exact ⟨fun t => g u w f c (s, t), (g u w f c).continuous.comp
        (Continuous.prodMk_right s)⟩
    else b s u w f m c
  have heq : ∀ (s : I) (u w : C) (f : u ⟶ w) (m : ℕ) (c : MorphismChain f m), m ≠ M →
      b' s u w f m c = b s u w f m c :=
    fun s u w f m c h => dif_neg h
  have htop : ∀ (s : I) (u w : C) (f : u ⟶ w) (c : MorphismChain f M) t,
      b' s u w f M c t = g u w f c (s, t) :=
    fun s u w f c t => by simp only [b', dif_pos]; rfl
  refine ⟨b', fun u w f m c => ?_, ?_, ?_, fun s =>
    ⟨fun u w f m c i t hm ht => ?_, fun u w f m c i t hm ht => ?_⟩⟩
  · by_cases h : m = M
    · subst h
      exact (g u w f c).continuous.congr fun q => (htop q.1 u w f c q.2).symm
    · simpa only [heq _ _ _ _ _ c h] using hc' u w f m c
  · funext u w f m c
    refine ContinuousMap.ext fun t => ?_
    by_cases h : m = M
    · subst h; rw [htop, hg₀]
    · rw [heq _ _ _ _ _ c h, h₀]
  · funext u w f m c
    refine ContinuousMap.ext fun t => ?_
    by_cases h : m = M
    · subst h; rw [htop, hg₁]
    · rw [heq _ _ _ _ _ c h, h₁]
  · rw [heq s u w f m (c.removeNth i) (by omega)]
    by_cases h : m + 1 = M
    · subst h
      rw [htop, hg u w f c i true s t (by simpa using ht)]
      refine (onSub_congr (b s) c rfl (fun q => ?_) _ _ t).symm
      simp only [skip, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split_ifs <;> simp at * <;> omega
    · rw [heq s u w f _ c h]; exact (hb s).1 u w f m c i t (by omega) ht
  · rw [heq s u (c.obj i) _ i (c.before i) (by omega),
      heq s (c.obj i) w _ _ (c.after i) (by omega)]
    by_cases h : m = M
    · subst h
      rw [htop, hg u w f c i false s t (by simpa using ht)]
      rfl
    · rw [heq s u w f _ c h]; exact (hb s).2 u w f m c i t (by omega) ht

/-- Two families have a path between them, coherent on no chain. -/
theorem exists_path {n : ℕ} (hC : HasChainsOfLengthAtMost C n) (b₀ b₁ : ChainFamily F k)
    (hk : n < k) : ∃ b : I → ChainFamily F k, IsBoxPath b ∧ b 0 = b₀ ∧ b 1 = b₁ := by
  classical
  have h : ∀ (u w : C) (f : u ⟶ w) (m : ℕ) (c : MorphismChain f m),
      ∃ g : C(I × (Fin m → I), BoxSpace k (F.src : F.hom f → F.obj u)),
        (∀ t, g (0, t) = b₀ u w f m c t) ∧ ∀ t, g (1, t) = b₁ u w f m c t := by
    intro u w f m c
    have hm := c.length_lt hC
    let S : Bool → Set (Fin (m + 1) → I) := fun e => {x | x 0 = if e then 1 else 0}
    have hS : ∀ e, IsClosed (S e) := fun e => isClosed_eq (continuous_apply _) continuous_const
    have hd : IsClosed (S false ∪ S true) := (hS _).union (hS _)
    let v : (Fin (m + 1) → I) → BoxSpace k (F.src : F.hom f → F.obj u) := fun x =>
      if x 0 = 1 then b₁ u w f m c (x ∘ Fin.succ) else b₀ u w f m c (x ∘ Fin.succ)
    have htail : Continuous fun x : Fin (m + 1) → I => (x ∘ Fin.succ : Fin m → I) :=
      continuous_pi fun _ => continuous_apply _
    have hv : ContinuousOn v (S false ∪ S true) := by
      refine ContinuousOn.union_of_isClosed ?_ ?_ (hS _) (hS _)
      · refine ((b₀ u w f m c).continuous.comp htail).continuousOn.congr fun x hx => ?_
        have hx' : x 0 = 0 := by simpa [S] using hx
        simp [v, hx']
      · refine ((b₁ u w f m c).continuous.comp htail).continuousOn.congr fun x hx => ?_
        have hx' : x 0 = 1 := by simpa [S] using hx
        simp [v, hx']
    obtain ⟨g, hg⟩ := exists_boxSpace_extension (l := m + 1) (by omega) hd
      ⟨fun x => v x, hv.domRestrict⟩
    refine ⟨⟨fun q => g (Fin.cons q.1 q.2), g.continuous.comp (continuous_pi fun j => ?_)⟩,
      fun t => ?_, fun t => ?_⟩
    · cases j using Fin.cases <;> simp <;> fun_prop
    · refine (hg ⟨Fin.cons 0 t, Or.inl (by simp [S])⟩).trans ?_
      simp [v, Function.comp_def]
    · refine (hg ⟨Fin.cons 1 t, Or.inr (by simp [S])⟩).trans ?_
      simp [v, Function.comp_def]
  choose g hg₀ hg₁ using h
  refine ⟨fun s u w f m c =>
    ⟨fun t => g u w f m c (s, t), (g u w f m c).continuous.comp (Continuous.prodMk_right s)⟩,
    fun u w f m c => (g u w f m c).continuous, ?_, ?_⟩
  · funext u w f m c
    exact ContinuousMap.ext fun t => hg₀ u w f m c t
  · funext u w f m c
    exact ContinuousMap.ext fun t => hg₁ u w f m c t

end ChainFamily

/-- In a dimension above the length of chains any two refinements of a diagram are joined by a
continuous path of refinements. -/
theorem BurnsideFunctor.SpatialRefinement.exists_path {n : ℕ} (hC : HasChainsOfLengthAtMost C n)
    (r₀ r₁ : F.SpatialRefinement hC.hasNoIdentityComposites k) (hk : n < k) :
    ∃ r : I → F.SpatialRefinement hC.hasNoIdentityComposites k, r 0 = r₀ ∧ r 1 = r₁ ∧
      ∀ {u w : C} {f : u ⟶ w} {m : ℕ} (c : MorphismChain f m),
        Continuous fun q : I × (Fin m → I) => (r q.1).boxes c q.2 := by
  suffices h : ∀ M, M ≤ n → ∃ b : I → ChainFamily F k, IsBoxPath b ∧ b 0 = r₀.toFamily ∧
      b 1 = r₁.toFamily ∧ ∀ s, (b s).IsCoherentBelow M by
    obtain ⟨b, hc', h₀, h₁, hb⟩ := h n le_rfl
    refine ⟨fun s => ⟨fun {u w f m} c => b s u w f m c, fun c i t ht a => ?_,
      fun c i t ht a a' h => ?_⟩, ?_, ?_, fun {u w f m} c => hc' u w f m c⟩
    · rw [(hb s).1 _ _ _ _ c i t (c.length_lt hC) ht]
    · rw [(hb s).2 _ _ _ _ c i t (c.length_lt hC) ht]
      exact F.compBoxes_box_comp _ _ _ ⟨(a', a), h⟩
    · simp only [h₀]; rfl
    · simp only [h₁]; rfl
  intro M
  induction M with
  | zero =>
    intro _
    obtain ⟨b, hc', h₀, h₁⟩ := ChainFamily.exists_path hC r₀.toFamily r₁.toFamily hk
    exact ⟨b, hc', h₀, h₁, fun _ => ⟨fun _ _ _ _ _ _ _ hm => absurd hm (Nat.not_lt_zero _),
      fun _ _ _ _ _ _ _ hm => absurd hm (Nat.not_lt_zero _)⟩⟩
  | succ M ih =>
    intro hM
    obtain ⟨b, hc', h₀, h₁, hb⟩ := ih (by omega)
    exact ChainFamily.exists_path_step hb hc' (r₀.isCoherentBelow_toFamily _)
      (r₁.isCoherentBelow_toFamily _) h₀ h₁ (by omega)

/-- In a dimension above that of the cube any two refinements of a functor are joined by a
continuous path of refinements. -/
theorem SpatialRefinement.exists_path {n : ℕ} {F : BurnsideCubeFunctor n}
    (r₀ r₁ : SpatialRefinement F k) (hk : n < k) :
    ∃ r : I → SpatialRefinement F k, r 0 = r₀ ∧ r 1 = r₁ ∧
      ∀ {u w : CubeVertex n} {m : ℕ} {c : Fin m → CubeVertex n} (hc : IsChainBetween u c w),
        Continuous fun q : I × (Fin m → I) => (r q.1).boxes hc q.2 := by
  obtain ⟨r, h₀, h₁, hr⟩ := BurnsideFunctor.SpatialRefinement.exists_path
    (hasChainsOfLengthAtMost_cube n) (r₀.toDiagram _) (r₁.toDiagram _) hk
  refine ⟨fun s => .ofDiagram (r s), by simp only [h₀, ofDiagram_toDiagram],
    by simp only [h₁, ofDiagram_toDiagram], fun {u w m c} hc => ?_⟩
  exact BoxSpace.isInducing_box.continuous_iff.2 <| continuous_pi fun a =>
    show Continuous fun q : I × (Fin m → I) =>
        ((r q.1).boxes hc.toMorphismChain q.2).box (.step hc.1 a) from
      (BoxSpace.continuous_box _).comp (hr hc.toMorphismChain)

end LinkHomology

end Canon
