import Canon.Lemmas.Supplements.CobordismAction.PictureProduct
import Canon.Lemmas.Supplements.CobordismAction.Proofs.BaseChange

/-!
# The framing of a base change along a picture

The product of a framed bordism with a picture and a relation between positions and points of the
strand region has the vertical vectors of the relation: a vertical vector of the bordism enters
through its value in the framing.  So a framing of the relation which is constant outside of the
core is a framing of the product, and its graph is the base change of the graph of the framing.

For this the picture has to be adapted to the relation: where the relation depends on the point of
the region, the derivative of the picture agrees with the framing, up to directions in which the
relation does not change.

## Main definitions

* `Supplements.IsFramedRegion E c U`: the set `U` is the graph of a framing of the part of `E` in
  an orthant.
* `Supplements.IsAdapted E P`: the picture `P` is adapted to `E`.

## Main results

* `Supplements.IsAdapted.mem_verticalSpace_iff`: the vertical vectors of the product.
* `Supplements.isFramedPart_baseChange`: the framing of the product.
-/

open Bundle Function Set Filter HigherBord HigherFusion CobordismSingularities
  CobordismSingularities.Collar
open scoped Matrix Topology

noncomputable section

namespace Supplements

variable {r r' a l c : ℕ} {k : Fin 3 → ℕ} {F X : Type} {V : X → Type}

/-- `U` is the graph of a framing of the part in the orthant of the first `c` coordinates of a
family `E` over the region of a picture: a continuous map on the vertical vectors there which is at
every point a linear isomorphism onto one fibre of the bundle `V`. -/
def IsFramedRegion [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
    (E : Set (Total a 3 l)) (c : ℕ) (U : Set (GraphInf F V 3 l)) : Prop :=
  ∃ Φ : orthantBundle E c → TotalSpace F V, Continuous Φ ∧
    (∀ x ∈ E, (∀ p : Fin a, (p : ℕ) < c → 0 ≤ x.1 p) →
      ∃ (b : X) (e : verticalSpace E x ≃ₗ[ℝ] V b),
        ∀ q : orthantBundle E c, ∀ hq : q.1.1 = x, Φ q = ⟨b, e ⟨q.1.2, hq ▸ q.2.1.2⟩⟩) ∧
    U = Set.range fun q : orthantBundle E c =>
      ((q.1.1.toInf, (extendZero a q.1.2.1, q.1.2.2)), Φ q)

/-- A function is continuous at a point near which it is a continuous function on a subset of
another space after a function which is continuous at the point. -/
theorem continuousAt_of_eventually_eq {X Y W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace W] {S : Set Y} {F : S → W} (hF : Continuous F) {g : X → W} {f : X → Y}
    {x : X} (hf : ContinuousAt f x) (h : ∀ᶠ q in 𝓝 x, ∃ h : f q ∈ S, g q = F ⟨f q, h⟩) :
    ContinuousAt g x := by
  obtain ⟨hx, hgx⟩ := h.self_of_nhds
  intro V hV
  rw [hgx] at hV
  obtain ⟨O, hO, hOV⟩ := mem_nhds_subtype S ⟨f x, hx⟩ _ |>.1 (hF.continuousAt hV)
  refine mem_map.2 ?_
  filter_upwards [hf hO, h] with q hq hq'
  obtain ⟨hqS, hgq⟩ := hq'
  rw [Set.mem_preimage, hgq]
  exact hOV (show (⟨f q, hqS⟩ : S).1 ∈ O from hq)

section Framing

variable [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] {b : ℕ} {J : Cell}
  {θ : Fin (l + 1) →o Fin (J.dim + 1)} {σ : FramedFamily r k l}
  {P : Set (PicturePoint l)} {ι : ℕ → ℕ} {C : Set (Fin 3 → ℝ)} {E : Set (Total a 3 l)}
  {U : Set (GraphInf F V 3 l)} {ρ : (Fin r' → ℝ) →L[ℝ] Fin r → ℝ}
  {ε : (Fin r' → ℝ) →L[ℝ] Fin a → ℝ}

/-- The picture `P` is adapted to the family `E` over the region: at the points of `E` over it, the
vectors of space by which the derivative of the picture differs from the framing are vertical. -/
def IsAdapted (E : Set (Total a 3 l)) (P : Set (PicturePoint l)) : Prop :=
  ∀ z ∈ P, ∀ y : Fin a → ℝ, (y, z.2.1, z.1.2.2) ∈ E → ∀ w : Fin 3 → ℝ,
    (0, z.2.2 0 *ᵥ w - w) ∈ verticalSpace E (y, z.2.1, z.1.2.2)

/-- Two images of the same point are equal or both outside of the core. -/
theorem IsImageOutside.eq_or_notMem {I : ∀ i : Fin 3, IntSimplex (k i) l} {G : Set (FramedGraph l)}
    {x : TotalInf 3 l} {q q' : Fin 3 → ℝ} (hq : IsImageOutside P C x q) (h : IsPicture J θ I G P)
    (hq' : IsImageOutside P C x q') : q = q' ∨ q ∉ C ∧ q' ∉ C := by
  obtain ⟨B, hB⟩ | ⟨hn, hq⟩ := hq <;> obtain ⟨B', hB'⟩ | ⟨hn', hq'⟩ := hq'
  · obtain ⟨r, ψ, A, -, -, hloc, -⟩ := h.smooth _ hB
    have hx := hloc.self_of_nhds (h.support _ hB)
    exact Or.inl ((congrArg Prod.fst ((hx _).1 hB)).trans (congrArg Prod.fst ((hx _).1 hB')).symm)
  · exact absurd hB (hn' _)
  · exact absurd hB' (hn _)
  · exact Or.inr ⟨hq, hq'⟩

/-- Two pairs with the same first entry are in a subspace together when their difference is. -/
theorem mem_iff_of_sub_mem {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] {T : Submodule ℝ (V × W)} {w w' : W} (h : ((0 : V), w - w') ∈ T) (v : V) :
    (v, w) ∈ T ↔ (v, w') ∈ T := by
  rw [← Submodule.add_mem_iff_left (x := (v, w')) T h, Prod.mk_add_mk, add_zero, add_sub_cancel]

/-- The vertical vectors of the product with an adapted picture: the vectors of positions that are
related to the value of a vertical vector in the framing. -/
theorem IsAdapted.mem_verticalSpace_iff (hP : IsAdapted E P) (hE : IsPictureRelation J θ C E b)
    (h : IsPicture J θ σ.I σ.graphInf P) (hρε : Bijective fun y => (ρ y, ε y)) {n : ℕ}
    (hn : n + b = 3 + a) {x : Total r' 3 l} (hx : (ρ x.1, x.2) ∈ σ.M) {q : Fin 3 → ℝ}
    (hq : IsImageOutside P C (Total.toInf (ρ x.1, x.2)) q) (hm : (ε x.1, q, x.2.2) ∈ E)
    (v : (Fin r' → ℝ) × (Fin 3 → ℝ)) :
    v ∈ verticalSpace (pictureProduct σ P ρ ε C E) x ↔
      ∃ hv : (ρ v.1, v.2) ∈ verticalSpace σ.M (ρ x.1, x.2),
        (ε v.1, framedValue σ ⟨_, hx⟩ ⟨_, hv⟩) ∈ verticalSpace E (ε x.1, q, x.2.2) := by
  obtain ⟨B, hB⟩ | ⟨hn', hq⟩ := hq
  · rw [hE.mem_verticalSpace_iff h hρε hn hB hx hm]
    exact exists_congr fun hv => mem_iff_of_sub_mem (hP _ hB _ hm _) _
  · rw [hE.mem_verticalSpace_iff_off h hρε hn hx hn' hq hm, ← exists_prop]
    obtain ⟨H, hH⟩ := hE.equation _ hm
    exact exists_congr fun hv => mem_iff_of_sub_mem ((hH.mem_verticalSpace_iff hm _).2
      (IsPictureRelation.fderiv_eq_zero_of_notMem hE hm hq hH _)) _

/-- **The framing of a base change.**  The base change of a framing of the relation `E`, constant
outside of the core, is a framing of the product with an adapted picture. -/
theorem isFramedPart_baseChange (hP : IsAdapted E P) (hE : IsPictureRelation J θ C E b)
    (h : IsPicture J θ σ.I σ.graphInf P) (hρε : Bijective fun y => (ρ y, ε y)) {n : ℕ}
    (hn : n + b = 3 + a) (hU : IsFramedRegion E c U)
    (hUC : ∀ z ∈ U, z.1.1.2.1 ∉ C → ∀ q ∉ C, (((z.1.1.1, (q, z.1.1.2.2)), z.1.2), z.2) ∈ U)
    (hιc : ∀ p, c ≤ ι p)
    (hι : ∀ y, extendZero r' y = push ι (extendZero r (ρ y)) + extendZero a (ε y)) :
    IsFramedPart (hE.family h hρε hn) c (baseChange ι C U σ.graphInf P) := by
  let N := hE.family h hρε hn
  change IsFramedPart N c _
  obtain ⟨Φ, hΦ, hlin, hUF⟩ := hU
  -- the orthant
  have hout : ∀ (v : ℕ → ℝ) {p}, p < c → push ι v p = 0 := fun v p hp =>
    Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => absurd (hιc q) (by omega)
  have hcoord : ∀ (y : Fin r' → ℝ) {p}, p < c → extendZero r' y p = extendZero a (ε y) p :=
    fun y p hp => by rw [hι, Pi.add_apply, hout _ hp, zero_add]
  have horth : ∀ y : Fin r' → ℝ, (∀ p : Fin r', (p : ℕ) < c → 0 ≤ y p) ↔
      ∀ p : Fin a, (p : ℕ) < c → 0 ≤ ε y p := by
    have key : ∀ {n : ℕ} (y : Fin n → ℝ), (∀ p : Fin n, (p : ℕ) < c → 0 ≤ y p) ↔
        ∀ p < c, 0 ≤ extendZero n y p := fun {n} y => by
      constructor
      · intro H p hp
        rw [extendZero]
        split_ifs with hpn
        exacts [H ⟨p, hpn⟩ hp, le_rfl]
      · intro H p hp
        simpa [extendZero] using H p hp
    intro y
    rw [key, key]
    exact forall₂_congr fun p hp => by rw [hcoord y hp]
  -- the framing does not see the point of space outside of the core
  have hΦC : ∀ p : orthantBundle E c, p.1.1.2.1 ∉ C → ∀ q ∉ C,
      ∃ h : ((p.1.1.1, q, p.1.1.2.2), p.1.2) ∈ orthantBundle E c, Φ ⟨_, h⟩ = Φ p := by
    intro p hp q hq
    have hz := hUC _ (hUF ▸ ⟨p, rfl⟩ : ((p.1.1.toInf, (extendZero a p.1.2.1, p.1.2.2)), Φ p) ∈ U)
      hp q hq
    rw [hUF] at hz
    obtain ⟨p', hp'⟩ := hz
    have e₁ : p'.1.1 = (p.1.1.1, q, p.1.1.2.2) := Total.toInf_injective
      (congrArg (fun z : GraphInf F V 3 l => z.1.1) hp')
    have e₂ := congrArg (fun z : GraphInf F V 3 l => z.1.2) hp'
    have e₃ : p'.1 = ((p.1.1.1, q, p.1.1.2.2), p.1.2) := Prod.ext e₁
      (Prod.ext (extendZero_injective a (congrArg Prod.fst e₂ :)) (congrArg Prod.snd e₂ :))
    exact ⟨e₃ ▸ p'.2, (congrArg Φ (Subtype.ext e₃.symm)).trans (congrArg Prod.snd hp' :)⟩
  -- the vectors of `N` over those of `σ` and of `E`
  choose im him himE using fun x : N.M => x.2.2
  have hvert := fun (x : N.M) => hP.mem_verticalSpace_iff hE h hρε hn x.2.1 (him x) (himE x)
  let xE : N.M → Total a 3 l := fun x => (ε x.1.1, im x, x.1.2.2)
  let τ : orthantBundle N.M c → Fin 3 → ℝ := fun q => framedValue σ ⟨_, q.2.1.1.1⟩
    ⟨(ρ q.1.2.1, q.1.2.2), ((hvert ⟨q.1.1, q.2.1.1⟩ _).1 q.2.1.2).1⟩
  have hτ : Continuous τ := by
    have h₁ : Continuous fun q : orthantBundle N.M c =>
        (⟨((ρ q.1.1.1, q.1.1.2), (ρ q.1.2.1, q.1.2.2)), q.2.1.1.1,
          ((hvert ⟨q.1.1, q.2.1.1⟩ _).1 q.2.1.2).1⟩ : verticalBundle σ.M) :=
      Continuous.subtype_mk (((ρ.continuous.comp (continuous_fst.comp (continuous_fst.comp
        continuous_subtype_val))).prodMk (continuous_snd.comp (continuous_fst.comp
          continuous_subtype_val))).prodMk ((ρ.continuous.comp (continuous_fst.comp
            (continuous_snd.comp continuous_subtype_val))).prodMk (continuous_snd.comp
              (continuous_snd.comp continuous_subtype_val)))) _
    exact (PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp
      ((Trivial.homeomorphProd PUnit (EuclideanSpace ℝ (Fin 3))).continuous.comp
        (σ.continuous_total.comp h₁)))
  let f : orthantBundle N.M c → orthantBundle E c := fun q =>
    ⟨(xE ⟨q.1.1, q.2.1.1⟩, (ε q.1.2.1, τ q)), ⟨himE _, ((hvert ⟨q.1.1, q.2.1.1⟩ _).1 q.2.1.2).2⟩,
      (horth _).1 q.2.2⟩
  refine ⟨fun q => Φ (f q), ?_, fun x hx hpos => ?_, ?_⟩
  · refine continuous_iff_continuousAt.2 fun q => ?_
    have hx : Continuous fun q : orthantBundle N.M c => q.1.1 :=
      continuous_fst.comp continuous_subtype_val
    have hε : ∀ {φ : orthantBundle N.M c → Fin 3 → ℝ}, ContinuousAt φ q →
        ContinuousAt (fun q => (((ε q.1.1.1, φ q, q.1.1.2.2), (ε q.1.2.1, τ q)) :
          Total a 3 l × ((Fin a → ℝ) × (Fin 3 → ℝ)))) q := fun hφ =>
      ((ε.continuous.comp (continuous_fst.comp hx)).continuousAt.prodMk (hφ.prodMk
        (continuous_snd.comp (continuous_snd.comp hx)).continuousAt)).prodMk
        ((ε.continuous.comp (continuous_fst.comp (continuous_snd.comp
          continuous_subtype_val))).prodMk hτ).continuousAt
    by_cases hex : ∃ u, ((Total.toInf (ρ q.1.1.1, q.1.1.2) : TotalInf 3 l), u) ∈ P
    · obtain ⟨u, hu⟩ := hex
      obtain ⟨ψ, hψ, hloc, -⟩ := h.exists_extension hu
      have hread : Continuous fun q : orthantBundle N.M c =>
          ((ρ q.1.1.1, q.1.1.2) : Total r 3 l) := IsPictureRelation.continuous_read.comp hx
      refine continuousAt_of_eventually_eq hΦ (hε (hψ.self_of_nhds.continuousAt.comp
        (f := fun q : orthantBundle N.M c => Total.toAmbient (ρ q.1.1.1, q.1.1.2))
        (Total.continuous_toAmbient.comp hread).continuousAt)) ?_
      filter_upwards [hread.continuousAt.eventually hloc] with q' hq'
      obtain ⟨A, hA⟩ := hq' q'.2.1.1.1
      have e : ψ (Total.toAmbient (ρ q'.1.1.1, q'.1.1.2)) = im ⟨q'.1.1, q'.2.1.1⟩ := by
        obtain ⟨B, hB⟩ | ⟨hn', -⟩ := him ⟨q'.1.1, q'.2.1.1⟩
        · exact (congrArg Prod.fst ((hA _).1 hB)).symm
        · exact absurd ((hA _).2 rfl) (hn' _)
      simp only [Function.comp_apply, e]
      exact ⟨(f q').2, rfl⟩
    · have hev := IsPictureRelation.eventually_notMem_core (ρ := ρ) h hE q.2.1.1.1
        (not_exists.1 hex)
      refine continuousAt_of_eventually_eq hΦ (hε (φ := fun _ => im ⟨q.1.1, q.2.1.1⟩)
        continuousAt_const) ?_
      filter_upwards [hx.continuousAt.eventually hev] with q' hq'
      obtain ⟨hm, hΦ'⟩ := hΦC (f q') (hq' _ (him ⟨q'.1.1, q'.2.1.1⟩)) _
        (hev.self_of_nhds _ (him ⟨q.1.1, q.2.1.1⟩))
      exact ⟨hm, hΦ'.symm⟩
  · obtain ⟨b, e, he⟩ := hlin (xE ⟨x, hx⟩) (himE _) ((horth _).1 hpos)
    let T : verticalSpace σ.M (ρ x.1, x.2) →ₗ[ℝ] Fin 3 → ℝ :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap ∘ₗ (σ.triv ⟨_, hx.1⟩).toLinearMap
    have hT : Injective T := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective.comp
      (σ.triv ⟨_, hx.1⟩).injective
    let R : verticalSpace N.M x →ₗ[ℝ] verticalSpace σ.M (ρ x.1, x.2) :=
      { toFun := fun v => ⟨(ρ v.1.1, v.1.2), ((hvert ⟨x, hx⟩ _).1 v.2).1⟩
        map_add' := fun v w => Subtype.ext (Prod.ext (map_add ρ _ _) rfl)
        map_smul' := fun s v => Subtype.ext (Prod.ext (map_smul ρ _ _) rfl) }
    let L : verticalSpace N.M x →ₗ[ℝ] verticalSpace E (xE ⟨x, hx⟩) :=
      { toFun := fun v => ⟨(ε v.1.1, T (R v)), ((hvert ⟨x, hx⟩ _).1 v.2).2⟩
        map_add' := fun v w => Subtype.ext (Prod.ext (map_add ε _ _) (map_add (T ∘ₗ R) v w))
        map_smul' := fun s v => Subtype.ext (Prod.ext (map_smul ε _ _) (map_smul (T ∘ₗ R) s v)) }
    have hL : Bijective L := by
      refine ⟨fun v w hvw => ?_, fun w => ?_⟩
      · have h₁ : ε v.1.1 = ε w.1.1 := congrArg (fun u => u.1.1) hvw
        have h₂ : R v = R w := hT (congrArg (fun u => u.1.2) hvw)
        have h₃ : ρ v.1.1 = ρ w.1.1 := congrArg (fun u => u.1.1) h₂
        exact Subtype.ext (Prod.ext (hρε.1 (Prod.ext h₃ h₁)) (congrArg (fun u => u.1.2) h₂))
      · obtain ⟨v, hv'⟩ := IsPictureRelation.exists_framedValue_eq ⟨_, hx.1⟩ w.1.2
        obtain ⟨y, hy⟩ := hρε.2 (v.1.1, w.1.1)
        obtain ⟨hρy, hεy⟩ : ρ y = v.1.1 ∧ ε y = w.1.1 := Prod.mk.inj hy
        have hyv : (ρ y, v.1.2) = v.1 := Prod.ext hρy rfl
        have hw : (ε y, framedValue σ ⟨_, hx.1⟩ ⟨(ρ y, v.1.2), hyv ▸ v.2⟩) = w.1 :=
          Prod.ext hεy ((congrArg _ (Subtype.ext hyv)).trans hv')
        exact ⟨⟨(y, v.1.2), (hvert ⟨x, hx⟩ _).2 ⟨hyv ▸ v.2, hw ▸ w.2⟩⟩, Subtype.ext hw⟩
    refine ⟨b, (LinearEquiv.ofBijective L hL).trans e, fun q hq => ?_⟩
    subst hq
    exact he (f q) rfl
  · subst hUF
    ext z
    constructor
    · rintro ⟨_, ⟨qM, rfl⟩, _, ⟨p, rfl⟩, h₀, h₁, h₂, h₃, h₄, h₅⟩
      obtain ⟨y, hy⟩ := hρε.2 (qM.1.1.1, p.1.1.1)
      obtain ⟨y', hy'⟩ := hρε.2 (qM.1.2.1, p.1.2.1)
      obtain ⟨hρy, hεy⟩ : ρ y = qM.1.1.1 ∧ ε y = p.1.1.1 := Prod.mk.inj hy
      obtain ⟨hρy', hεy'⟩ : ρ y' = qM.1.2.1 ∧ ε y' = p.1.2.1 := Prod.mk.inj hy'
      have ex : (ρ y, qM.1.1.2) = qM.1.1 := Prod.ext hρy rfl
      have ev : (ρ y', qM.1.2.2) = qM.1.2 := Prod.ext hρy' rfl
      have him' : IsImageOutside P C (Total.toInf (ρ y, qM.1.1.2)) p.1.1.2.1 := ex.symm ▸ h₀
      have eE : (ε y, p.1.1.2.1, qM.1.1.2.2) = p.1.1 := Prod.ext hεy (Prod.ext rfl h₁.symm)
      have hyN : (y, qM.1.1.2) ∈ N.M := ⟨ex.symm ▸ qM.2.1, _, him', eE.symm ▸ p.2.1.1⟩
      have hy'M : (ρ y', qM.1.2.2) ∈ verticalSpace σ.M (ρ y, qM.1.1.2) := by
        rw [ex, ev]
        exact qM.2.2
      have eτ : framedValue σ ⟨_, hyN.1⟩ ⟨(ρ y', qM.1.2.2), hy'M⟩ = p.1.2.2 := by
        have key : ∀ {x v} (hx : x ∈ σ.M) (hv : v ∈ verticalSpace σ.M x), x = qM.1.1 →
            v = qM.1.2 → framedValue σ ⟨x, hx⟩ ⟨v, hv⟩ =
              frameValue (((qM.1.1.toInf, (extendZero r qM.1.2.1, qM.1.2.2)), σ.total qM) :
                FramedGraph l) := by
          rintro _ _ _ _ rfl rfl
          rfl
        exact (key _ _ ex ev).trans h₂.symm
      have ew : (ε y', framedValue σ ⟨_, hyN.1⟩ ⟨(ρ y', qM.1.2.2), hy'M⟩) = p.1.2 :=
        Prod.ext hεy' eτ
      have hy'N : (y', qM.1.2.2) ∈ verticalSpace N.M (y, qM.1.1.2) := by
        refine (hP.mem_verticalSpace_iff hE h hρε hn hyN.1 him' (eE.symm ▸ p.2.1.1) _).2 ⟨hy'M, ?_⟩
        change (ε y', framedValue σ ⟨_, hyN.1⟩ ⟨(ρ y', qM.1.2.2), hy'M⟩) ∈
          verticalSpace E (ε y, p.1.1.2.1, qM.1.1.2.2)
        rw [ew, eE]
        exact p.2.1.2
      let q : orthantBundle N.M c := ⟨((y, qM.1.1.2), (y', qM.1.2.2)), ⟨hyN, hy'N⟩,
        (horth y).2 (hεy ▸ p.2.2)⟩
      have hq : Φ (f q) = Φ p := by
        rcases him'.eq_or_notMem h (him ⟨q.1.1, q.2.1.1⟩) with he | ⟨hp, hi⟩
        · exact congrArg Φ (Subtype.ext (Prod.ext (Prod.ext hεy (Prod.ext he.symm h₁.symm)) ew))
        · obtain ⟨hm, hΦ'⟩ := hΦC p hp _ hi
          refine (congrArg Φ (Subtype.ext (Prod.ext ?_ ew))).trans hΦ'
          exact Prod.ext hεy (Prod.ext rfl h₁.symm)
      refine ⟨q, Prod.ext (Prod.ext ?_ ?_) ?_⟩
      · rw [h₃]
        refine Prod.ext ((hι y).trans ?_) rfl
        rw [hρy, hεy]
        rfl
      · rw [h₄]
        refine Prod.ext ((hι y').trans ?_) rfl
        rw [hρy', hεy']
      · rw [h₅]
        exact hq
    · rintro ⟨q, rfl⟩
      refine ⟨_, ⟨⟨((ρ q.1.1.1, q.1.1.2), (ρ q.1.2.1, q.1.2.2)), q.2.1.1.1,
        ((hvert ⟨q.1.1, q.2.1.1⟩ _).1 q.2.1.2).1⟩, rfl⟩, _, ⟨f q, rfl⟩,
        him ⟨q.1.1, q.2.1.1⟩, rfl, rfl, ?_, ?_, rfl⟩
      · exact Prod.ext (hι _) rfl
      · exact Prod.ext (hι _) rfl

end Framing

end Supplements
