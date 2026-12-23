import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.BoxInterpolation
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscSpaceMaps
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.MemberTame

/-!
# The union of the pieces over a family of boxes

The pieces of a family of framed bordisms over the boxes of one family, united, are a tame framed
family. A map of boxes with an invertible map of indices induces weak equivalences of their disc
spaces: over a vertex the inclusion of the fibres is swept out by interpolated boxes.

## Main definitions

* `Canon.Bordism.FamilyBoxes.unitedMember`: the union of the pieces.

## Main results

* `Canon.Bordism.FamilyBoxes.hasTransports_unitedMember`: it has transports, so it is tame.
* `Canon.Bordism.FamilyBoxes.isWeakEquivalence_discSpaceMap_united`: the weak equivalences.
-/

open CategoryTheory Opposite Set Simplicial

namespace Canon.Bordism

variable {n : ℕ}

/-- A family open in the pullback of another along a composite is open in the pullback of any
open pullback of that one between them which contains it. -/
theorem IsOpenPullback.of_comp {a b c : SimplexCategory} {g : a ⟶ b} {e' : b ⟶ c} {e : a ⟶ c}
    (he : g ≫ e' = e) {T : Set (Point n a.len)} {T' : Set (Point n b.len)}
    {Q : Set (Point n c.len)} (h : IsOpenPullback e T Q) (h' : IsOpenPullback e' T' Q)
    (hmem : ∀ p ∈ T, (p.1, TopologicalSimplex.map g p.2) ∈ T') : IsOpenPullback g T T' := by
  subst he
  intro p hp
  refine ⟨hmem p hp, ?_⟩
  filter_upwards [(h p hp).2] with q hq
  refine ⟨fun hqT ↦ hmem q hqT, fun hqT' ↦ hq.2 ?_⟩
  have := (h' _ hqT').1
  rwa [TopologicalSimplex.map_comp]

namespace FibreTransport

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Type*} [TopologicalSpace P]

/-- Transports in families separated by disjoint open sets unite. -/
theorem nonempty_iUnion {ι : Type*} {S O : ι → Set (E × P)} {path : C(P × unitInterval, P)}
    (hO : ∀ i, IsOpen (O i)) (hdisj : Pairwise (Function.onFun Disjoint O))
    (hSO : ∀ i, S i ⊆ O i) (hΦ : ∀ i, Nonempty (FibreTransport (S i) path)) :
    Nonempty (FibreTransport (⋃ i, S i) path) := by
  classical
  let Φ : ∀ i, FibreTransport (S i) path := fun i ↦ (hΦ i).some
  let F : E × (P × unitInterval) → E := fun x ↦
    if h : ∃ i, (x.1, x.2.1) ∈ O i then (Φ h.choose).toFun x else x.1
  have huniq : ∀ {y i j}, y ∈ O i → y ∈ O j → i = j := fun hi hj ↦
    by_contra fun h ↦ Set.disjoint_left.1 (hdisj h) hi hj
  have heq : ∀ {x : E × (P × unitInterval)} {i}, (x.1, x.2.1) ∈ O i → F x = (Φ i).toFun x :=
    fun {x i} hx ↦ by
      have h : ∃ j, (x.1, x.2.1) ∈ O j := ⟨i, hx⟩
      rw [show F x = (Φ h.choose).toFun x from dif_pos h, huniq h.choose_spec hx]
  let D : ι → Set (E × (P × unitInterval)) := fun i ↦
    (Φ i).domain ∩ (fun x ↦ (x.1, x.2.1)) ⁻¹' O i
  have hD : ∀ i, IsOpen (D i) := fun i ↦
    (Φ i).isOpen_domain.inter ((hO i).preimage (by fun_prop))
  have hin : ∀ {q : E × P} {i}, q ∈ O i → q ∈ ⋃ j, S j → q ∈ S i := fun {q i} hqi hq ↦ by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hq
    exact huniq (hSO j hj) hqi ▸ hj
  exact ⟨{
    toFun := F
    domain := ⋃ i, D i
    isOpen_domain := isOpen_iUnion hD
    isSmoothAlongFibres := IsSmoothAlongFibres.of_local fun x hx ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact ⟨D i, hD i, hi,
        ((Φ i).isSmoothAlongFibres.mono inter_subset_left).congr (hD i) fun y hy ↦ heq hy.2⟩
    mem_domain := fun q hq u ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      exact mem_iUnion.2 ⟨i, (Φ i).mem_domain q hi u, hSO i hi⟩
    mem := fun q hq u ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      rw [heq (x := (q.1, (q.2, u))) (hSO i hi)]
      exact mem_iUnion.2 ⟨i, (Φ i).mem q hi u⟩
    apply_zero := fun q hq ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      rw [heq (x := (q.1, (q.2, 0))) (hSO i hi)]
      exact (Φ i).apply_zero q hi
    stationary := fun q hq hst u ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      rw [heq (x := (q.1, (q.2, u))) (hSO i hi)]
      exact (Φ i).stationary q hi hst u
    injOn := fun s u e he e' he' h ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.1 he
      obtain ⟨j, hj⟩ := mem_iUnion.1 he'
      dsimp only at h
      rw [heq (x := (e, (s, u))) (hSO i hi), heq (x := (e', (s, u))) (hSO j hj)] at h
      have := (Φ j).mem (e', s) hj u
      obtain rfl : i = j := huniq (hSO i ((Φ i).mem (e, s) hi u)) (by rw [h]; exact hSO j this)
      exact (Φ i).injOn s u hi hj h
    injective_fibreDeriv := fun q hq u v hv h0 ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      have hnhds : ∀ᶠ e in nhds q.1, (e, q.2) ∈ O i :=
        ((hO i).preimage (by fun_prop : Continuous fun e ↦ (e, q.2))).mem_nhds (hSO i hi)
      have hF : fibreDeriv F (q.1, (q.2, u)) = fibreDeriv (Φ i).toFun (q.1, (q.2, u)) :=
        Filter.EventuallyEq.fderiv_eq (hnhds.mono fun e he ↦ heq (x := (e, (q.2, u))) he)
      have hT : tangentConeAt ℝ {e | (e, q.2) ∈ ⋃ j, S j} q.1 =
          tangentConeAt ℝ {e | (e, q.2) ∈ S i} q.1 :=
        tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2 (Filter.eventuallyEq_set.2
          (hnhds.mono fun e he ↦ ⟨fun h ↦ hin he h, fun h ↦ mem_iUnion.2 ⟨i, h⟩⟩)))
      rw [hT] at hv
      exact (Φ i).injective_fibreDeriv q hi u v hv (hF ▸ h0) }⟩

end FibreTransport

namespace FamilyBoxes

variable {m : ℕ} {k : MultiSimplex n} {a : SimplexCategory} {Y : SegalGamma}
  (b : StructuredFamily (framingStructure n) m (fun i ↦ (k i).len) a) (f : SegalGamma.mk m ⟶ Y)

/-- The pieces of one family of boxes, united, are open in the pullback of the family. -/
theorem isOpenPullback_iUnion_member (X : FamilyBoxes k b.family.intervals) :
    IsOpenPullback X.toParam (⋃ β, member b.family f X β) b.family.total := by
  intro p hp
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
  obtain ⟨hmem, hev⟩ := isOpenPullback_member b.family f X β p hβ
  refine ⟨hmem, hev.mono fun q hq ↦ ⟨fun h ↦ ?_, fun h ↦ mem_iUnion.2 ⟨β, hq.2 h⟩⟩⟩
  obtain ⟨β', hβ'⟩ := mem_iUnion.1 h
  exact (isOpenPullback_member b.family f X β' q hβ').1

/-- The union of the pieces over one family of boxes, with the restricted framing. -/
noncomputable def unitedMember (X : FamilyBoxes k b.family.intervals) : FramedMember n X.base where
  carrier := ⋃ β, member b.family f X β
  exists_chart := by
    obtain ⟨N, hN, hT⟩ := b.family.isBordismFamily_total.exists_chart
    exact ⟨N, (isOpenPullback_iUnion_member b f X).chart hN hT⟩
  framing := Framing.pull (isOpenPullback_iUnion_member b f X) b.str

/-- The united pieces have transports. -/
theorem hasTransports_unitedMember (X : FamilyBoxes k b.family.intervals) :
    (unitedMember b f X).HasTransports := by
  classical
  let φ : Fin m → Option (Fin 1) := fun γ ↦ (f.toFun γ).map fun _ ↦ 0
  choose N₀ hN₀ using exists_fibreTransport_cutPart b.family X φ
  obtain ⟨N₁, hN₁⟩ := b.family.isBordismFamily_total.exists_chart_le
  obtain ⟨hzero, hfam⟩ := hN₁ (max (Finset.univ.sup N₀) N₁) (le_max_right _ _)
  refine ⟨max (Finset.univ.sup N₀) N₁,
    ((isOpenPullback_iUnion_member b f X).chart hzero hfam).1, fun p ↦ ?_⟩
  set N := max (Finset.univ.sup N₀) N₁
  have hU : inclPoint N ⁻¹' (⋃ β, member b.family f X β) =
      ⋃ c, inclPoint N ⁻¹' cutPart b.family X φ c := by
    rw [← preimage_iUnion]
    congr 1
    ext q
    simp only [mem_iUnion, mem_cutPart]
    constructor
    · rintro ⟨β, hbox, γ, hf, hγ⟩
      exact ⟨_, hbox, γ, by simp [φ, hf], hγ⟩
    · rintro ⟨c, hbox, γ, hf, hγ⟩
      obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 hf
      exact ⟨finProdFinEquiv (y, c), by simpa [member] using ⟨hbox, γ, hy, hγ⟩⟩
  show Nonempty (FibreTransport (inclPoint N ⁻¹' (⋃ β, member b.family f X β)) _)
  rw [hU]
  exact FibreTransport.nonempty_iUnion
    (O := fun c ↦ (fun x : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex X.base.len ↦
      (x.1.2, x.2)) ⁻¹' X.box c)
    (fun c ↦ (X.isOpen_box c).preimage (by fun_prop))
    (fun c c' h ↦ (X.disjoint_box h).preimage _)
    (fun c q hq ↦ ((mem_cutPart b.family X).1 hq).1)
    (fun c ↦ hN₀ c N ((Finset.le_sup (Finset.mem_univ c)).trans (le_max_left _ _)) _
      (TopologicalSimplex.contraction_zero p))

/-- A map of boxes with an invertible map of indices makes the united pieces an open part of the
united pieces. -/
theorem isOpenPart_unitedMember {X X' : FamilyBoxes k b.family.intervals} (u : X ⟶ X')
    [IsIso u.index] : (unitedMember b f X).IsOpenPart u.base (unitedMember b f X') := by
  have h := IsOpenPullback.of_comp u.base_comp (isOpenPullback_iUnion_member b f X)
    (isOpenPullback_iUnion_member b f X') fun p hp ↦ ?_
  · exact ⟨h, ((b.str : Framing (a := a) b.family.total).pull_pull _ h _ u.base_comp).symm⟩
  obtain ⟨β, hbox, γ, hf, hγ⟩ := mem_iUnion.1 hp
  obtain ⟨c', hc'⟩ : ∃ c', (SegalGamma.ofSimplicesHom u.index).toFun (finProdFinEquiv.symm β).2 =
      some c' := by
    refine Option.ne_none_iff_exists'.1 fun h ↦ ?_
    have := congrArg (fun g ↦ g.toFun (finProdFinEquiv.symm β).2)
      (IsIso.hom_inv_id ((SegalGamma.ofSimplices n).map u.index.op))
    change ((SegalGamma.ofSimplicesHom u.index).toFun _).bind _ = some _ at this
    rw [h] at this
    cases this
  refine mem_iUnion.2 ⟨finProdFinEquiv ((finProdFinEquiv.symm β).1, c'),
    (isOpenPullback_member_of_hom b.family (Category.comp_id f) u ?_ ?_ p ⟨hbox, γ, hf, hγ⟩).1⟩
  · simp only [Equiv.symm_apply_apply]
    rfl
  · simpa using hc'

/-- Fibres of united pieces over one point of the parameters of the family have one framing. -/
theorem fibreLE_unitedMember {X Z : FamilyBoxes k b.family.intervals}
    {p : TopologicalSimplex X.base.len} {q : TopologicalSimplex Z.base.len}
    (hpq : TopologicalSimplex.map X.toParam p = TopologicalSimplex.map Z.toParam q)
    (h : fibre (⋃ β, member b.family f X β) p ⊆ fibre (⋃ β, member b.family f Z β) q) :
    (unitedMember b f X).FibreLE p (unitedMember b f Z) q :=
  fun _ he ↦ ⟨h he, congrArg (b.str : Framing (a := a) b.family.total).vec
    (Subtype.ext (Prod.ext rfl hpq.symm))⟩

/-- A map of boxes with an invertible map of indices induces weak equivalences of the spaces of
discs in the united pieces. -/
theorem isWeakEquivalence_discSpaceMap_united {X X' : FamilyBoxes k b.family.intervals}
    (u : X ⟶ X') [IsIso u.index] (j : ℕ) :
    IsWeakEquivalence
      (FramedMember.discSpaceMap (isOpenPart_unitedMember b f u) (SegalGamma.mk j)) := by
  let v : ⦋0⦌ ⟶ X.base := SimplexCategory.const ⦋0⦌ X.base 0
  obtain ⟨Z, τ, hparam, h₀, h₁, hsub⟩ := exists_interpolate f u v
  have hbase : TopologicalSimplex.map (v ≫ u.base) point₀ =
      TopologicalSimplex.map u.base (TopologicalSimplex.map v point₀) := by
    rw [TopologicalSimplex.map_comp, ContinuousMap.comp_apply]
  rw [hbase] at h₁
  have hX' : TopologicalSimplex.map X'.toParam
        (TopologicalSimplex.map u.base (TopologicalSimplex.map v point₀)) =
      TopologicalSimplex.map X.toParam (TopologicalSimplex.map v point₀) := by
    rw [← u.base_comp, TopologicalSimplex.map_comp, ContinuousMap.comp_apply]
  exact FramedMember.isWeakEquivalence_discSpaceMap (W := unitedMember b f Z) _
    (hasTransports_unitedMember b f X).isTame (hasTransports_unitedMember b f X').isTame
    (hasTransports_unitedMember b f Z).isTame
    (TopologicalSimplex.map v point₀) τ
    (fibreLE_unitedMember b f (hparam _) h₀.le)
    (fibreLE_unitedMember b f (hX'.trans (hparam _).symm) h₁.ge)
    (fibreLE_unitedMember b f ((hparam _).trans hX'.symm) h₁.le)
    (fun s ↦ fibreLE_unitedMember b f (hparam _).symm (hsub _)) j

end FamilyBoxes

end Canon.Bordism
