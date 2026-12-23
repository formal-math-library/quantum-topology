import Canon.CobordismSingularities.Collar.Proofs.PointPush
import Canon.Lemmas.Bordism.Higher.Box
import Canon.Lemmas.Supplements.CobordismAction.Proofs.BaseChangeFramed

/-!
# The strata of a base change along pictures

Let `U` be a framing of the part in an orthant of a family over the strand region of a cell which
is symmetric in the coordinates of the orthant and constant outside of a core.  Its base changes to
disjoint framed bordisms with adapted pictures are disjoint framed manifolds with corners, as the
strata of a bordism with singularities are.

## Main results

* `Supplements.IsPictureRelation.preimage`, `Supplements.IsFramedRegion.preimage`: relations and
  framings pull back along operators of the parameters.
* `Supplements.isStratum_baseChange`: the base changes form a stratum.
-/

open Bundle Function Set Filter HigherBord HigherFusion CobordismSingularities
  CobordismSingularities.Collar
open scoped ContDiff Topology

noncomputable section

namespace Supplements

section Preimage

variable {a b c j l l' : ℕ} {Z : Type} {J : Cell} {θ : Fin (l + 1) →o Fin (J.dim + 1)}
  {C : Set (Fin 3 → ℝ)} {E : Set (Total a 3 l)} {H : Ambient a 3 l → Fin b → ℝ}

/-- The pull back of the equation of a relation along an operator of parameters. -/
theorem IsRelationAt.preimage (f : Fin (l' + 1) →o Fin (l + 1)) {p : Total a 3 l'}
    (h : IsRelationAt J θ E H (Total.map f p)) :
    IsRelationAt J (θ.comp f) (Total.map f ⁻¹' E) (fun e => H (Ambient.map a 3 f e)) p := by
  have hder : ∀ u : (Fin a → ℝ) × (Fin 3 → ℝ),
      fderiv ℝ (fun e => H (Ambient.map a 3 f e)) p.toAmbient (u.1, u.2, 0) =
        fderiv ℝ H (Total.map f p).toAmbient (u.1, u.2, 0) := fun u => by
    have h₁ : HasFDerivAt H (fderiv ℝ H (Total.map f p).toAmbient)
        (Ambient.map a 3 f p.toAmbient) :=
      (h.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h₂ : HasFDerivAt (fun e => H (Ambient.map a 3 f e)) _ p.toAmbient :=
      h₁.comp p.toAmbient (Ambient.map a 3 f).hasFDerivAt
    rw [h₂.fderiv, ContinuousLinearMap.comp_apply, Ambient.map_apply]
    simp
  refine ⟨?_, (Total.continuous_map f).continuousAt.eventually h.mem_iff, fun w => ?_,
    fun hs w => ?_⟩
  · exact ((Ambient.map a 3 f).continuous.continuousAt.eventually h.smooth).mono fun e he =>
      he.comp e (Ambient.map a 3 f).contDiff.contDiffAt
  · exact (h.surjective w).imp fun u hu => (hder u).trans hu
  · have e : (p.2.1, ExtSimplex.map (θ.comp f) p.2.2) =
        ((Total.map f p).2.1, ExtSimplex.map θ (Total.map f p).2.2) :=
      Prod.ext rfl (ExtSimplex.map_comp f θ p.2.2)
    exact (h.slab (e ▸ hs) w).imp fun u hu => ⟨hu.1, (hder u).trans hu.2⟩

/-- The vertical vectors of the pull back of a relation are those of the relation. -/
theorem IsPictureRelation.verticalSpace_preimage (h : IsPictureRelation J θ C E b)
    (f : Fin (l' + 1) →o Fin (l + 1)) {x : Total a 3 l'} (hx : Total.map f x ∈ E) :
    verticalSpace (Total.map f ⁻¹' E) x = verticalSpace E (Total.map f x) := by
  obtain ⟨H, hH⟩ := h.equation _ hx
  ext v
  rw [(hH.preimage f).mem_verticalSpace_iff hx, hH.mem_verticalSpace_iff hx]
  have h₁ : HasFDerivAt H (fderiv ℝ H (Total.map f x).toAmbient)
      (Ambient.map a 3 f x.toAmbient) :=
    (hH.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have h₂ : HasFDerivAt (fun e => H (Ambient.map a 3 f e)) _ x.toAmbient :=
    h₁.comp x.toAmbient (Ambient.map a 3 f).hasFDerivAt
  rw [h₂.fderiv, ContinuousLinearMap.comp_apply, Ambient.map_apply]
  simp

/-- The pull back of a relation along an operator of parameters is a relation. -/
theorem IsPictureRelation.preimage (h : IsPictureRelation J θ C E b)
    (f : Fin (l' + 1) →o Fin (l + 1)) :
    IsPictureRelation J (θ.comp f) C (Total.map f ⁻¹' E) b where
  equation p hp := (h.equation _ hp).elim fun _ hH => ⟨_, hH.preimage f⟩
  bounded := h.bounded.subset (by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hp, rfl⟩)
  closed := h.closed.preimage (Total.continuous_map f)
  isClosed_core := h.isClosed_core
  core := h.core
  constant p hp hpC q hq := h.constant _ hp hpC q hq

end Preimage

section Framing

variable {a c l l' : ℕ} {F X : Type} {V : X → Type} [TopologicalSpace X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] {E : Set (Total a 3 l)} {U : Set (GraphInf F V 3 l)}

/-- The pull back of a framing along a map of parameters is a framing of the pull back. -/
theorem IsFramedRegion.preimage (h : IsFramedRegion E c U) (f : Fin (l' + 1) → Fin (l + 1))
    (hv : ∀ x : Total a 3 l', Total.map f x ∈ E →
      verticalSpace (Total.map f ⁻¹' E) x = verticalSpace E (Total.map f x)) :
    IsFramedRegion (Total.map f ⁻¹' E) c (GraphInf.map f ⁻¹' U) := by
  obtain ⟨Φ, hΦ, hlin, rfl⟩ := h
  let φ : orthantBundle (Total.map f ⁻¹' E) c → orthantBundle E c := fun q =>
    ⟨(Total.map f q.1.1, q.1.2), ⟨q.2.1.1, hv _ q.2.1.1 ▸ q.2.1.2⟩, q.2.2⟩
  have hφ : Continuous φ := Continuous.subtype_mk
    (((Total.continuous_map f).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)) _
  refine ⟨fun q => Φ (φ q), hΦ.comp hφ, fun x hx hpos => ?_, ?_⟩
  · obtain ⟨b, e, he⟩ := hlin (Total.map f x) hx hpos
    refine ⟨b, (LinearEquiv.ofEq _ _ (hv x hx)).trans e, fun q hq => ?_⟩
    subst hq
    exact he (φ q) rfl
  · ext z
    constructor
    · rintro ⟨q, hq⟩
      have h₁ : q.1.1.toInf = TotalInf.map f z.1.1 := congrArg (fun y => y.1.1) hq
      have hx : Total.map f (q.1.1.1, z.1.1.2) = q.1.1 :=
        Prod.ext rfl (congrArg Prod.snd h₁).symm
      have hxE : Total.map f (q.1.1.1, z.1.1.2) ∈ E := hx.symm ▸ q.2.1.1
      let q' : orthantBundle (Total.map f ⁻¹' E) c := ⟨((q.1.1.1, z.1.1.2), q.1.2),
        ⟨hxE, (hv _ hxE).symm ▸ hx.symm ▸ q.2.1.2⟩, q.2.2⟩
      have hq' : φ q' = q := Subtype.ext (Prod.ext hx rfl)
      have hΦ' : Φ q = z.2 := congrArg Prod.snd hq
      exact ⟨q', Prod.ext (Prod.ext (Prod.ext (congrArg (fun y : TotalInf 3 l => y.1) h₁) rfl)
        (congrArg (fun y => y.1.2) hq)) ((congrArg Φ hq').trans hΦ')⟩
    · rintro ⟨q, rfl⟩
      exact ⟨φ q, rfl⟩

end Framing

section Coordinates

variable {a r : ℕ}

/-- The last `r` coordinates of `ℝ^(a+r)`. -/
def lastCoords (a r : ℕ) : (Fin (a + r) → ℝ) →L[ℝ] Fin r → ℝ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd a i)

/-- The first `a` coordinates of `ℝ^(a+r)`. -/
def firstCoords (a r : ℕ) : (Fin (a + r) → ℝ) →L[ℝ] Fin a → ℝ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd r i)

/-- The last and the first coordinates together are all. -/
theorem bijective_lastCoords_firstCoords :
    Bijective fun y : Fin (a + r) → ℝ => (lastCoords a r y, firstCoords a r y) := by
  refine ⟨fun y y' h => funext fun i => ?_, fun z => ⟨Fin.append z.2 z.1, ?_⟩⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact congrFun (congrArg Prod.snd h :) i
    · exact congrFun (congrArg Prod.fst h :) i
  · exact Prod.ext (funext fun i => Fin.append_right _ _ i) (funext fun i => Fin.append_left _ _ i)

/-- A vector of `ℝ^(a+r)` is the sum of its first coordinates and of its last ones, placed behind
them. -/
theorem extendZero_eq_push_add (y : Fin (a + r) → ℝ) :
    extendZero (a + r) y = push (a + ·) (extendZero r (lastCoords a r y)) +
      extendZero a (firstCoords a r y) := by
  funext i
  rw [Pi.add_apply]
  by_cases hi : i < a
  · have hi' : i ∉ Set.range (a + ·) := fun ⟨q, hq⟩ => by
      have : a + q = i := hq
      omega
    rw [push_apply_of_notMem hi', zero_add]
    simp only [extendZero, dif_pos hi, dif_pos (Nat.lt_add_right r hi)]
    rfl
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hi)
    rw [push_apply (add_right_injective a) _ q]
    by_cases hq : q < r
    · simp only [extendZero, dif_pos (Nat.add_lt_add_left hq a), dif_pos hq, dif_neg hi, add_zero]
      rfl
    · simp [extendZero, hq]

variable {l : ℕ} {F X : Type} {V : X → Type} {C : Set (Fin 3 → ℝ)} {U : Set (GraphInf F V 3 l)}

/-- The base change with the positions of the manifold behind those of the family over the region,
moved along a map of the coordinates that fixes the latter. -/
theorem image_posTriple_baseChange {e ι ι' : ℕ → ℕ} (he : e.Injective) (hι : ι.Injective)
    (hU : ∀ z ∈ U, push e z.1.1.1 = z.1.1.1 ∧ push e z.1.2.1 = z.1.2.1)
    (hcomp : e ∘ ι = ι') (G : Set (FramedGraph l)) (P : Set (PicturePoint l)) :
    posTriple (push e) '' baseChange ι C U G P = baseChange ι' C U G P := by
  subst hcomp
  ext z
  constructor
  · rintro ⟨z, ⟨zM, hM, zU, hzU, h₁, h₂, h₃, h₄, h₅, h₆⟩, rfl⟩
    refine ⟨zM, hM, zU, hzU, h₁, h₂, h₃, ?_, ?_, h₆⟩
    · rw [posTriple, h₄]
      simp only [push_add he, push_push he hι, (hU zU hzU).1]
    · rw [posTriple, h₅]
      simp only [push_add he, push_push he hι, (hU zU hzU).2]
  · rintro ⟨zM, hM, zU, hzU, h₁, h₂, h₃, h₄, h₅, h₆⟩
    refine ⟨(((push ι zM.1.1.1 + zU.1.1.1, zM.1.1.2), (push ι zM.1.2.1 + zU.1.2.1, zM.1.2.2)),
      zU.2), ⟨zM, hM, zU, hzU, h₁, h₂, h₃, rfl, rfl, rfl⟩, Prod.ext (Prod.ext ?_ ?_) h₆.symm⟩
    · rw [posTriple, h₄]
      simp only [push_add he, push_push he hι, (hU zU hzU).1]
    · rw [posTriple, h₅]
      simp only [push_add he, push_push he hι, (hU zU hzU).2]

end Coordinates

section Stratum

variable {a b c l m n : ℕ} {k : Fin 3 → ℕ} {J : Cell} {θ : Fin (l + 1) →o Fin (J.dim + 1)}
  {C : Set (Fin 3 → ℝ)} {E : Set (Total a 3 l)} {ι : ℕ → ℕ}

/-- The base changes of a framing over the region to disjoint framed bordisms with adapted pictures
are framings of the parts in the orthant of disjoint symmetric families, in a common `ℝ^r`. -/
theorem exists_isFramedPart_baseChange {F X : Type} {V : X → Type} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [TopologicalSpace (TotalSpace F V)] {U : Set (GraphInf F V 3 l)}
    (hE : IsPictureRelation J θ C E b) (hn : n + b = 3 + a) (hsym : IsSymmetric E c)
    (hca : c ≤ a) (hU : IsFramedRegion E c U)
    (hUC : ∀ z ∈ U, z.1.1.2.1 ∉ C → ∀ q ∉ C, (((z.1.1.1, (q, z.1.1.2.2)), z.1.2), z.2) ∈ U)
    (hι : ι.Injective) (hιa : ∀ p, a ≤ ι p) (p : FramedTuple m k l)
    {P : Fin m → Set (PicturePoint l)} (hP : ∀ β, IsPicture J θ p.1.1 (p.1.2 β) (P β))
    (hPE : ∀ β, IsAdapted E (P β)) :
    ∃ (r : ℕ) (τ : Fin m → PBordSimplex (r + 1) n 3 k l),
      Pairwise (onFun Disjoint fun β => (τ β).M) ∧ ∀ β, (τ β).I = p.1.1 ∧ IsSymmetric (τ β).M c ∧
        IsFramedPart (τ β) c (baseChange ι C U (p.1.2 β) (P β)) := by
  obtain ⟨⟨r, hr⟩, hdisj⟩ := p.2
  choose σ hI hG using hr
  have hP' : ∀ β, IsPicture J θ (σ β).I (σ β).graphInf (P β) := fun β => by
    rw [hI, hG]
    exact hP β
  let N : Fin m → PBordSimplex (a + r) n 3 k l := fun β =>
    hE.family (hP' β) bijective_lastCoords_firstCoords hn
  have hNdisj : Pairwise (onFun Disjoint fun β => (N β).M) := fun β β' hne => by
    have key : ∀ {β} {x : Total (a + r) 3 l}, x ∈ (N β).M →
        Total.toInf (lastCoords a r x.1, x.2) ∈ FramedGraph.support (p.1.2 β) := fun {β x} hx => by
      rw [← hG β]
      exact (σ β).image_graphInf.ge ⟨_, hx.1, rfl⟩
    exact Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 (hdisj hne) (key hx) (key hx')
  have hNsym : ∀ β, IsSymmetric (N β).M c := by
    rintro β x ⟨hx, q, hq, hm⟩ i hi
    obtain ⟨i, rfl⟩ : ∃ i' : Fin a, Fin.castAdd r i' = i := ⟨⟨i, hi.trans_le hca⟩, rfl⟩
    have h₁ : lastCoords a r (update x.1 (Fin.castAdd r i) (-x.1 (Fin.castAdd r i))) =
        lastCoords a r x.1 := funext fun i' => update_of_ne (fun h => by
      have := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega) _ _
    have h₂ : firstCoords a r (update x.1 (Fin.castAdd r i) (-x.1 (Fin.castAdd r i))) =
        update (firstCoords a r x.1) i (-firstCoords a r x.1 i) := funext fun i' => by
      rcases eq_or_ne i' i with rfl | hne
      · rw [update_self]
        exact update_self _ _ _
      · rw [update_of_ne hne]
        exact update_of_ne (fun h => hne (Fin.castAdd_injective _ _ h)) _ _
    refine ⟨h₁.symm ▸ hx, q, h₁.symm ▸ hq, ?_⟩
    change (firstCoords a r (update x.1 (Fin.castAdd r i) (-x.1 (Fin.castAdd r i))), q, x.2.2) ∈ E
    rw [h₂]
    exact hsym _ hm i hi
  have hN : ∀ β, IsFramedPart (N β) c (baseChange (a + ·) C U (p.1.2 β) (P β)) := fun β => by
    rw [← hG β]
    exact isFramedPart_baseChange (hPE β) hE (hP' β) bijective_lastCoords_firstCoords hn hU hUC
      (fun p => hca.trans (Nat.le_add_right a p)) extendZero_eq_push_add
  let e : ℕ → ℕ := fun q => if q < a then q else ι (q - a)
  have he : e.Injective := fun q q' hqq => by
    simp only [e] at hqq
    split_ifs at hqq with h₁ h₂ h₂
    · exact hqq
    · exact absurd (hιa (q' - a)) (by omega)
    · exact absurd (hιa (q - a)) (by omega)
    · have := hι hqq
      omega
  obtain ⟨r', τ, hτdisj, hτ⟩ := exists_pushed_doubles he (h := c)
    (fun p hp => if_pos (hp.trans_le hca)) N hNdisj hNsym hN
  have hUe : ∀ z ∈ U, push e z.1.1.1 = z.1.1.1 ∧ push e z.1.2.1 = z.1.2.1 := by
    obtain ⟨F, -, -, rfl⟩ := hU
    rintro _ ⟨q, rfl⟩
    have key : ∀ v : Fin a → ℝ, push e (extendZero a v) = extendZero a v := fun v =>
      push_eq_self he fun i hi => if_pos (by
        by_contra h
        exact hi (dif_neg h))
    exact ⟨key _, key _⟩
  refine ⟨r', τ, hτdisj, fun β => ⟨(hτ β).1.trans (hI β), (hτ β).2.1, ?_⟩⟩
  have := (hτ β).2.2
  rwa [image_posTriple_baseChange he (add_right_injective a) hUe
    (funext fun p => by simp [e] : e ∘ (a + ·) = ι)] at this

/-- The base changes of a framing over the region to disjoint framed bordisms with adapted pictures
form a stratum. -/
theorem isStratum_baseChange {j : ℕ} {Z : Type} {U : Set (StratumGraph 3 j Z l)}
    (hE : IsPictureRelation J θ C E b) (hb : 3 - j + b = 3 + a) (hsym : IsWallSymmetric E c)
    (hca : c ≤ a) (hU : IsFramedRegion E c U)
    (hUC : ∀ z ∈ U, z.1.1.2.1 ∉ C → ∀ q ∉ C, (((z.1.1.1, (q, z.1.1.2.2)), z.1.2), z.2) ∈ U)
    (hι : ι.Injective) (hιa : ∀ p, a ≤ ι p) (p : FramedTuple m k l)
    {P : Fin m → Set (PicturePoint l)} (hP : ∀ β, IsPicture J θ p.1.1 (p.1.2 β) (P β))
    (hPE : ∀ β, IsAdapted E (P β)) :
    IsStratum c p.1.1 fun β => baseChange ι C U (p.1.2 β) (P β) :=
  (exists_isFramedPart_baseChange hE hb hsym hca hU hUC hι hιa p hP hPE).imp' (· + 1) fun _ h => h

end Stratum

end Supplements
