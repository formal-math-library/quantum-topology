import Canon.CobordismSingularities.Datum
import Canon.Lemmas.CobordismSingularities.Structured.ProductStrata
import Canon.Lemmas.Supplements.CobordismAction.FillGraph

/-!
# The filled tuples

Filling the strands and beads of the members of a tuple of disjoint framed three-manifolds with
strands and beads gives a tuple of disjoint framed bordisms.

## Main definitions

* `CobordismSingularities.fillTuple`: the filled tuple.
-/

open Bundle Function HigherBord Supplements
open scoped ContDiff

noncomputable section

namespace CobordismSingularities

/-- The radial coordinates of a stratum that belong to its corners are not negative. -/
theorem IsStratum.radial_nonneg {n j c l m : ℕ} {K : Fin n → ℕ} {L : Type}
    {I : ∀ d : Fin n, IntSimplex (K d) l} {G : Fin m → Set (StratumGraph n j L l)}
    (h : IsStratum c I G) {β : Fin m} {z : StratumGraph n j L l} (hz : z ∈ G β) {p : ℕ}
    (hp : p < c) : 0 ≤ z.1.1.1 p := by
  obtain ⟨r, σ, -, hσ⟩ := h
  obtain ⟨-, -, F, -, -, hG⟩ := hσ β
  rw [hG] at hz
  obtain ⟨q, rfl⟩ := hz
  show 0 ≤ extendZero r q.1.1.1 p
  by_cases hr : p < r
  · simpa [extendZero, hr] using q.2.2 ⟨p, hr⟩ hp
  · simp [extendZero, hr]

/-- Different members of a stratum have no common points. -/
theorem IsStratum.fst_ne {n j c l m : ℕ} {K : Fin n → ℕ} {L : Type}
    {I : ∀ d : Fin n, IntSimplex (K d) l} {G : Fin m → Set (StratumGraph n j L l)}
    (h : IsStratum c I G) {β β' : Fin m} (hne : β ≠ β') {z z' : StratumGraph n j L l}
    (hz : z ∈ G β) (hz' : z' ∈ G β') : z.1.1 ≠ z'.1.1 := fun e => by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  obtain ⟨x, hx, hxz⟩ := (hσ β).2.2.exists_mem hz
  obtain ⟨x', hx', hxz'⟩ := (hσ β').2.2.exists_mem hz'
  obtain rfl := Total.toInf_injective (hxz.symm.trans (e.trans hxz'))
  exact Set.disjoint_left.1 (hdisj hne) hx hx'

/-- A coordinate that vanishes on a stratum vanishes on its double. -/
theorem IsFramedGraph.extendZero_eq_zero {r n j w l : ℕ} {K : Fin n → ℕ} {A : Type}
    {σ : PBordSimplex r (n - j) n K l} {G : Set (StratumGraph n j A l)} (h : IsFramedGraph σ w G)
    (hsym : IsWallSymmetric σ.M w) {p : ℕ} (hp : w ≤ p) (hG : ∀ z ∈ G, z.1.1.1 p = 0)
    {x : Total r n l} (hx : x ∈ σ.M) : extendZero r x.1 p = 0 := by
  obtain ⟨F, -, -, hGF⟩ := h
  let y : Total r n l := ((fun p : Fin r => if (p : ℕ) < w then |x.1 p| else x.1 p), x.2)
  have hq : (y, 0) ∈ cornerBundle σ.M w :=
    ⟨⟨(hsym.mem_abs_iff x).2 hx, Submodule.zero_mem _⟩, fun p hp => by simp [y, hp]⟩
  have hz : ((y.toInf, (extendZero r 0, 0)), F ⟨(y, 0), hq⟩) ∈ G := by
    rw [hGF]
    exact ⟨⟨(y, 0), hq⟩, rfl⟩
  have h0 : extendZero r y.1 p = 0 := hG _ hz
  by_cases hr : p < r
  · simpa [y, extendZero, hr, hp.not_gt] using h0
  · simp [extendZero, hr]

/-- The models of the products of the members of a stratum with a level set. -/
theorem IsStratum.exists_levelModels {n j w l m q c : ℕ} [NeZero n] {K : Fin n → ℕ} {A : Type}
    {I : ∀ d : Fin n, IntSimplex (K d) l} {G : Fin m → Set (StratumGraph n j A l)}
    (h : IsStratum w I G) {L : Fin q → ℕ} {H : (Fin q → ℝ) → Fin c → ℝ}
    {Φ : (Fin q → ℝ) → (Fin q → ℝ) × EuclideanSpace ℝ (Fin (n - j)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)} (hL : Injective L) (hw : ∀ p, w ≤ L p)
    (hG : ∀ β, ∀ z ∈ G β, ∀ p, z.1.1.1 (L p) = 0) (hH : ContDiff ℝ ∞ H)
    (hd : ∀ v, H v = 0 → Surjective (fderiv ℝ H v)) (hb : Bornology.IsBounded (H ⁻¹' {0}))
    (hc : c ≤ q) (hm : n + c = n - j + q)
    (hΦc : Continuous fun p : (Fin q → ℝ) × ((Fin q → ℝ) × EuclideanSpace ℝ (Fin (n - j))) =>
      Φ p.1 p.2) {O : Set (Fin q → ℝ)}
    (hΦ : ∀ s ∈ O, H s = 0 → ∀ u v, fderiv ℝ H s u = 0 → Φ s (u, v) = 0 → u = 0 ∧ v = 0) :
    ∃ B, ∀ N ≥ B, ∀ β, ∃ ρ : PBordSimplex N n n K l, ρ.I = I ∧
      GraphInf.support _ _ (levelProduct L H Φ (G β)) =
        Total.toInf '' {x | x ∈ ρ.M ∧ ∀ p < w, 0 ≤ extendZero N x.1 p} ∧
      IsFramedOver ρ {x | (∀ p < w, 0 < extendZero N x.1 p) ∧
        (fun i => extendZero N x.1 (L i)) ∈ O} (levelProduct L H Φ (G β)) := by
  obtain ⟨r, σ, -, hσ⟩ := h
  have key : ∀ β, ∀ x ∈ (σ β).M, ∀ p, extendZero r x.1 (L p) = 0 := fun β x hx p =>
    (hσ β).2.2.extendZero_eq_zero (hσ β).2.1 (hw p) (fun z hz => hG β z hz p) hx
  choose B hB using fun β => exists_levelModel (σ β) (hσ β).2.2 hL hw (key β) hH hd hb hc hm hΦc hΦ
  refine ⟨∑ β, B β, fun N hN β => ?_⟩
  obtain ⟨ρ, h1, h2, h3⟩ :=
    hB β N ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ β)).trans hN)
  exact ⟨ρ, h1.trans (hσ β).1, h2, h3⟩

/-- A point of the products of two graphs with a level set comes from one point of both. -/
theorem levelProduct_fst_unique {n j q c l : ℕ} {A : Type} {L : Fin q → ℕ}
    {H : (Fin q → ℝ) → Fin c → ℝ}
    {Φ : (Fin q → ℝ) → (Fin q → ℝ) × EuclideanSpace ℝ (Fin (n - j)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)} {G G' : Set (StratumGraph n j A l)}
    (hG : ∀ y ∈ G, ∀ i, y.1.1.1 (L i) = 0) (hG' : ∀ y ∈ G', ∀ i, y.1.1.1 (L i) = 0)
    {z z' : GraphInf (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n l}
    (hz : z ∈ levelProduct L H Φ G) (hz' : z' ∈ levelProduct L H Φ G') (e : z'.1.1 = z.1.1) :
    ∃ y ∈ G, ∃ y' ∈ G', y.1.1 = y'.1.1 := by
  obtain ⟨y, hy, v, u, -, -, e1, -⟩ := hz
  obtain ⟨y', hy', v', u', -, -, e1', -⟩ := hz'
  rw [e1, e1'] at e
  obtain ⟨e2, e3⟩ := Prod.mk.inj e
  refine ⟨y, hy, y', hy', Prod.ext (funext fun p => ?_) e3.symm⟩
  by_cases hp : ∃ i, L i = p
  · obtain ⟨i, rfl⟩ := hp
    rw [hG y hy, hG' y' hy']
  · have := congrFun e2 p
    rw [Pi.add_apply, Pi.add_apply, extend_apply' _ _ _ hp, extend_apply' _ _ _ hp] at this
    simpa using this.symm

section Glue

variable {V E : Type} {l m : ℕ} {K : Fin 3 → ℕ}

/-- The regular part is the product with a point. -/
theorem levelProduct_point (G : Set (StratumGraph 3 0 PUnit l)) :
    levelProduct (Fin.elim0 : Fin 0 → ℕ) (0 : (Fin 0 → ℝ) → Fin 0 → ℝ)
      (fun _ => LinearMap.snd ℝ _ _) G = strandComplement G := by
  have h0 : ∀ s : Fin 0 → ℝ, (extend (Fin.elim0 : Fin 0 → ℕ) s 0 : ℕ → ℝ) = 0 := fun s =>
    funext fun p => extend_apply' _ _ _ fun ⟨i, _⟩ => i.elim0
  ext z
  constructor
  · rintro ⟨zS, hS, v, u, -, -, e1, e2, e3⟩
    rw [h0, add_zero] at e1 e2
    have : ((z.1, ⟨WithTopology.toTopology ⊥ PUnit.unit, z.2.snd⟩) : StratumGraph 3 0 PUnit l) =
        zS := Prod.ext (Prod.ext e1 e2) (by rw [e3]; rfl)
    show _ ∈ G
    rw [this]
    exact hS
  · intro hz
    refine ⟨_, hz, 0, 0, rfl, map_zero _, ?_, ?_, rfl⟩
    · rw [h0, add_zero]
    · rw [h0, add_zero]

variable {I : ∀ d : Fin 3, IntSimplex (K d) l} {G₀ : Fin m → Set (StratumGraph 3 0 PUnit l)}
  {G₂ : Fin m → Set (StratumGraph 3 2 V l)} {G₃ : Fin m → Set (StratumGraph 3 3 E l)}

/-- The filled manifolds are framed bordisms when near the strands and beads they are the products
with the discs and balls. -/
theorem exists_strSimplex_fillGraph (t₀ : IsStratum 3 I G₀) (t₂ : IsStratum 1 I G₂)
    (t₃ : IsStratum 0 I G₃)
    (c₂ : ∀ β, ∀ z ∈ G₂ β, ∀ i : Fin 4, z.1.1.1 ((![1, 2, 3, 4] : Fin 4 → ℕ) i) = 0)
    (c₃ : ∀ β, ∀ z ∈ G₃ β, ∀ i : Fin 7, z.1.1.1 i = 0)
    (hwall : ∀ β, ∀ z ∈ strandComplement (G₀ β), 0 < z.1.1.1 2)
    (hcap : ∀ β, ∃ ε : (Fin 3 → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily I) ∧
      (∀ q ∈ boxFamily I, 0 < ε q ∧ ε q ≤ 1) ∧
        ∀ z : FramedGraph l, 0 < z.1.1.1 0 → z.1.1.1 1 < ε z.1.1.2 →
          (z ∈ fillGraph (G₀ β) (G₂ β) (G₃ β) ↔
            z ∈ levelProduct ![1, 2, 3, 4] capEquation capFrame (G₂ β)))
    (hball : ∀ β, ∃ ε : (Fin 3 → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily I) ∧
      (∀ q ∈ boxFamily I, 0 < ε q ∧ ε q ≤ 1) ∧
        ∀ z : FramedGraph l, z.1.1.1 0 < ε z.1.1.2 →
          (z ∈ fillGraph (G₀ β) (G₂ β) (G₃ β) ↔
            z ∈ levelProduct Fin.val ballEquation ballFrame (G₃ β))) :
    ∃ r : ℕ, ∀ β : Fin m, ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin 3))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) r 3 3 K l,
        σ.I = I ∧ σ.graphInf = fillGraph (G₀ β) (G₂ β) (G₃ β) := by
  obtain ⟨B₀, h₀⟩ := t₀.exists_levelModels (L := (Fin.elim0 : Fin 0 → ℕ))
    (H := (0 : (Fin 0 → ℝ) → Fin 0 → ℝ)) (Φ := fun _ => LinearMap.snd ℝ _ _) (O := Set.univ)
    (Function.injective_of_subsingleton _) (fun i => i.elim0) (fun _ _ _ i => i.elim0)
    contDiff_const (fun v _ y => ⟨0, Subsingleton.elim _ _⟩) (Set.toFinite _).isBounded le_rfl rfl
    (continuous_snd.comp continuous_snd) fun s _ _ u v _ h => ⟨Subsingleton.elim _ _, h⟩
  obtain ⟨B₂, h₂⟩ := t₂.exists_levelModels (L := ![1, 2, 3, 4])
    (O := {v | v 0 < 1}) (by decide) (by decide) c₂ contDiff_capEquation
    surjective_fderiv_capEquation isBounded_capEquation (by norm_num) rfl
    continuous_capFrame fun s hs hs' u v hu h => capFrame_injective hs' hs hu h
  obtain ⟨B₃, h₃⟩ := t₃.exists_levelModels (L := (Fin.val : Fin 7 → ℕ))
    (O := {v | v 0 < 1}) Fin.val_injective (fun i => Nat.zero_le _) c₃ contDiff_ballEquation
    surjective_fderiv_ballEquation isBounded_ballEquation (by norm_num) rfl
    continuous_ballFrame fun s hs hs' u v hu h => ballFrame_injective hs' hs hu h
  refine ⟨B₀ + B₂ + B₃, fun β => ?_⟩
  set N := B₀ + B₂ + B₃ with hN
  obtain ⟨ρ₀, i₀, s₀, f₀⟩ := h₀ N (by omega) β
  obtain ⟨ρ₂, i₂, s₂, f₂⟩ := h₂ N (by omega) β
  obtain ⟨ρ₃, i₃, s₃, f₃⟩ := h₃ N (by omega) β
  rw [levelProduct_point] at s₀ f₀
  have hc : ∀ i, Continuous fun x : Total N 3 l => extendZero N x.1 i := fun i =>
    (continuous_extendZero_apply N i).comp continuous_fst
  let M₀ : Set (Total N 3 l) := {x | x ∈ ρ₀.M ∧ ∀ i < 3, 0 ≤ extendZero N x.1 i}
  let M₂ : Set (Total N 3 l) := {x | (x ∈ ρ₂.M ∧ ∀ i < 1, 0 ≤ extendZero N x.1 i) ∧
    extendZero N x.1 1 ≤ 0}
  let M₃ : Set (Total N 3 l) := {x | (x ∈ ρ₃.M ∧ ∀ i < 0, 0 ≤ extendZero N x.1 i) ∧
    extendZero N x.1 0 ≤ 0}
  have hsupp : GraphInf.support _ _ (fillGraph (G₀ β) (G₂ β) (G₃ β)) =
      Total.toInf '' (M₀ ∪ M₂ ∪ M₃) := by
    ext y
    constructor
    · rintro ⟨z, (h | ⟨h, h'⟩) | ⟨h, h'⟩, rfl⟩
      · obtain ⟨x, hx, e⟩ := s₀.subset ⟨z, h, rfl⟩
        exact ⟨x, Or.inl (Or.inl hx), e⟩
      · obtain ⟨x, hx, e⟩ := s₂.subset ⟨z, h, rfl⟩
        exact ⟨x, Or.inl (Or.inr ⟨hx, (congrArg (fun y => y.1 1) e).trans_le h'⟩), e⟩
      · obtain ⟨x, hx, e⟩ := s₃.subset ⟨z, h, rfl⟩
        exact ⟨x, Or.inr ⟨hx, (congrArg (fun y => y.1 0) e).trans_le h'⟩, e⟩
    · rintro ⟨x, (h | ⟨h, h'⟩) | ⟨h, h'⟩, rfl⟩
      · obtain ⟨z, hz, e⟩ := s₀.superset ⟨x, h, rfl⟩
        exact ⟨z, Or.inl (Or.inl hz), e⟩
      · obtain ⟨z, hz, e⟩ := s₂.superset ⟨x, h, rfl⟩
        exact ⟨z, Or.inl (Or.inr ⟨hz, (congrArg (fun y => y.1 1) e).trans_le h'⟩), e⟩
      · obtain ⟨z, hz, e⟩ := s₃.superset ⟨x, h, rfl⟩
        exact ⟨z, Or.inr ⟨hz, (congrArg (fun y => y.1 0) e).trans_le h'⟩, e⟩
  have hbox : ∀ x ∈ M₀ ∪ M₂ ∪ M₃, x.2 ∈ boxFamily I := by
    rintro x ((h | h) | h)
    · exact i₀ ▸ ρ₀.subset_box x h.1
    · exact i₂ ▸ ρ₂.subset_box x h.1.1
    · exact i₃ ▸ ρ₃.subset_box x h.1.1
  have hbdd : Bornology.IsBounded (Prod.fst '' (M₀ ∪ M₂ ∪ M₃)) := by
    rw [Set.image_union, Set.image_union]
    exact ((ρ₀.isBounded.subset (Set.image_mono fun x h => h.1)).union
      (ρ₂.isBounded.subset (Set.image_mono fun x h => h.1.1))).union
        (ρ₃.isBounded.subset (Set.image_mono fun x h => h.1.1))
  have hclosed : ∀ x ∈ closure (M₀ ∪ M₂ ∪ M₃), x.2 ∈ boxFamily I → x ∈ M₀ ∪ M₂ ∪ M₃ := by
    intro x hx hxI
    rw [closure_union, closure_union] at hx
    have hpos : ∀ w, IsClosed {x : Total N 3 l | ∀ i < w, 0 ≤ extendZero N x.1 i} := fun w => by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le continuous_const (hc i)
    rcases hx with (h | h) | h
    · exact Or.inl (Or.inl ⟨ρ₀.isClosed x (closure_mono (fun x h => h.1) h) (i₀.symm ▸ hxI),
        closure_minimal (fun x h => h.2) (hpos 3) h⟩)
    · exact Or.inl (Or.inr ⟨⟨ρ₂.isClosed x (closure_mono (fun x h => h.1.1) h) (i₂.symm ▸ hxI),
        closure_minimal (fun x h => h.1.2) (hpos 1) h⟩,
          closure_minimal (fun x h => h.2) (isClosed_le (hc 1) continuous_const) h⟩)
    · exact Or.inr ⟨⟨ρ₃.isClosed x (closure_mono (fun x h => h.1.1) h) (i₃.symm ▸ hxI),
        closure_minimal (fun x h => h.1.2) (hpos 0) h⟩,
          closure_minimal (fun x h => h.2) (isClosed_le (hc 0) continuous_const) h⟩
  have hloc : ∀ x ∈ M₀ ∪ M₂ ∪ M₃, ∃ (σ : PBordSimplex N 3 3 K l) (U : Set (Total N 3 l)),
      σ.I = I ∧ IsOpen U ∧ x ∈ U ∧ IsFramedOver σ U (fillGraph (G₀ β) (G₂ β) (G₃ β)) := by
    intro x hx
    obtain ⟨ε₂, k₂, l₂, m₂⟩ := hcap β
    obtain ⟨ε₃, k₃, l₃, m₃⟩ := hball β
    have hbox' : IsOpen {x : Total N 3 l | x.2 ∈ boxFamily I} :=
      (PictureTuple.isOpen_boxFamily I).preimage continuous_snd
    have hop : ∀ {ε : (Fin 3 → ℝ) × ExtSimplex l → ℝ}, ContinuousOn ε (boxFamily I) → ∀ i,
        IsOpen {x : Total N 3 l | x.2 ∈ boxFamily I ∧ extendZero N x.1 i < ε x.2} := by
      intro ε hε i
      have h : IsOpen ({x : Total N 3 l | x.2 ∈ boxFamily I} ∩
          (fun x => ε x.2 - extendZero N x.1 i) ⁻¹' Set.Ioi 0) :=
        ((hε.comp continuous_snd.continuousOn fun x hx => hx).sub
          (hc i).continuousOn).isOpen_inter_preimage hbox' isOpen_Ioi
      refine (congrArg IsOpen (Set.ext fun x => ?_)).mpr h
      exact and_congr_right fun _ => sub_pos.symm
    have hxI := hbox x hx
    by_cases hx0 : extendZero N x.1 0 < ε₃ x.2
    · refine ⟨ρ₃, _, i₃, hop k₃ 0, ⟨hxI, hx0⟩, f₃.mono (fun y hy => ?_) fun y hy v f => m₃ _ hy.2⟩
      exact ⟨fun p hp => absurd hp (Nat.not_lt_zero p), hy.2.trans_le (l₃ _ hy.1).2⟩
    have hpos0 : 0 < extendZero N x.1 0 := (l₃ _ hxI).1.trans_le (not_lt.1 hx0)
    by_cases hx1 : extendZero N x.1 1 < ε₂ x.2
    · refine ⟨ρ₂, _, i₂, (hop k₂ 1).inter (isOpen_lt continuous_const (hc 0)), ⟨⟨hxI, hx1⟩, hpos0⟩,
        f₂.mono (fun y hy => ?_) fun y hy v f => m₂ _ hy.2 hy.1.2⟩
      exact ⟨fun p hp => (Nat.lt_one_iff.1 hp).symm ▸ hy.2, hy.1.2.trans_le (l₂ _ hy.1.1).2⟩
    have hpos1 : 0 < extendZero N x.1 1 := (l₂ _ hxI).1.trans_le (not_lt.1 hx1)
    have hreg : ∀ z : FramedGraph l, 0 < z.1.1.1 0 → 0 < z.1.1.1 1 →
        (z ∈ fillGraph (G₀ β) (G₂ β) (G₃ β) ↔ z ∈ strandComplement (G₀ β)) := fun z h0 h1 =>
      ⟨fun h => h.elim (fun h => h.resolve_right fun h => h.2.not_gt h1) fun h =>
        absurd h.2 h0.not_ge, fun h => Or.inl (Or.inl h)⟩
    obtain ⟨z, hz, hzx⟩ := hsupp.superset ⟨x, hx, rfl⟩
    have hpos2 : 0 < extendZero N x.1 2 := by
      have hz0 : 0 < z.1.1.1 0 := by rw [show z.1.1 = x.toInf from hzx]; exact hpos0
      have hz1 : 0 < z.1.1.1 1 := by rw [show z.1.1 = x.toInf from hzx]; exact hpos1
      have := hwall β z ((hreg z hz0 hz1).1 hz)
      rwa [show z.1.1 = x.toInf from hzx] at this
    refine ⟨ρ₀, _, i₀, ((isOpen_lt continuous_const (hc 0)).inter
      (isOpen_lt continuous_const (hc 1))).inter (isOpen_lt continuous_const (hc 2)),
      ⟨⟨hpos0, hpos1⟩, hpos2⟩, f₀.mono (fun y hy => ⟨fun p hp => ?_, trivial⟩)
        fun y hy v f => hreg _ hy.1.1 hy.1.2⟩
    interval_cases p
    · exact hy.1.1
    · exact hy.1.2
    · exact hy.2
  obtain ⟨τ, h1, -, h2⟩ := exists_strSimplex_of_local I hsupp hbox hbdd hclosed hloc
  exact ⟨τ, h1, h2⟩

end Glue

section Local

variable {V E : Type} {s t : E → V} {l m : ℕ} {K : Fin 3 → ℕ}
  (p : (strandDatum s t).toShape.Tuple m K l) (β : Fin m)

/-- A member of a tuple with its strands and beads filled. -/
def fillMember : Set (FramedGraph l) := fillGraph (p.1.2 0 β) (p.1.2 2 β) (p.1.2 3 β)

/-- The strands do not use the coordinates of the discs. -/
theorem strand_coordinates {z : StratumGraph 3 2 V l} (hz : z ∈ p.1.2 2 β) (i : Fin 4) :
    z.1.1.1 ((![1, 2, 3, 4] : Fin 4 → ℕ) i) = 0 := by
  refine (p.2.cones.1 2 β z hz _ ?_).1
  fin_cases i <;> simp [stratumCoords]

/-- The beads do not use the coordinates of the balls. -/
theorem bead_coordinates {z : StratumGraph 3 3 E l} (hz : z ∈ p.1.2 3 β) {i : ℕ} (hi : i < 7) :
    z.1.1.1 i = 0 := by
  refine (p.2.cones.1 3 β z hz _ ?_).1
  interval_cases i <;> simp [stratumCoords]

/-- Away from the strands and beads the filled manifold is the regular part. -/
theorem mem_fillMember_iff_regular {z : FramedGraph l} (h0 : 0 < z.1.1.1 0) (h1 : 0 < z.1.1.1 1) :
    z ∈ fillMember p β ↔ z ∈ strandComplement (p.1.2 0 β) :=
  ⟨fun h => h.elim (fun h => h.resolve_right fun h => h.2.not_gt h1) fun h => absurd h.2 h0.not_ge,
    fun h => Or.inl (Or.inl h)⟩

/-- There are no walls: the radial coordinate of codimension one is positive. -/
theorem wall_pos {z : FramedGraph l} (hz : z ∈ strandComplement (p.1.2 0 β)) : 0 < z.1.1.1 2 := by
  obtain ⟨ε, -, hpos, hε⟩ := p.2.cones.2 0 0 β
  refine (hpos _ (p.subset_box 0 β hz)).trans_le (not_lt.1 fun h => ?_)
  obtain ⟨zS, -⟩ := (hε _ h).1 hz
  exact PEmpty.elim zS.2.proj.ofTopology

/-- Near the strands the filled manifold is the product with the disc. -/
theorem exists_mem_fillMember_iff_cap : ∃ ε : (Fin 3 → ℝ) × ExtSimplex l → ℝ,
    ContinuousOn ε (boxFamily p.1.1) ∧ (∀ q ∈ boxFamily p.1.1, 0 < ε q ∧ ε q ≤ 1) ∧
      ∀ z : FramedGraph l, 0 < z.1.1.1 0 → z.1.1.1 1 < ε z.1.1.2 →
        (z ∈ fillMember p β ↔ z ∈ levelProduct ![1, 2, 3, 4] capEquation capFrame (p.1.2 2 β)) := by
  obtain ⟨ε, hc, hpos, hε⟩ := p.2.cones.2 1 0 β
  refine ⟨fun q => min (ε q) 1, ContinuousOn.inf hc continuousOn_const, fun q hq =>
    ⟨lt_min (hpos q hq) one_pos, min_le_right _ _⟩, fun z h0 h1 => ?_⟩
  obtain ⟨h1, h1'⟩ := lt_min_iff.1 h1
  have key : 0 ≤ z.1.1.1 1 → (z ∈ strandComplement (p.1.2 0 β) ↔
      z ∈ levelProduct ![1, 2, 3, 4] capEquation capFrame (p.1.2 2 β)) := fun h =>
    (hε _ h1).trans (mem_levelProduct_cap_iff s t (fun z hz => strand_coordinates p β hz 0) h
      h1').symm
  constructor
  · rintro ((h | h) | h)
    · exact (key ((p.2.strata 0).radial_nonneg h (by norm_num))).1 h
    · exact h.1
    · exact absurd h.2 h0.not_ge
  · intro h
    rcases le_total (z.1.1.1 1) 0 with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inl (Or.inl ((key h').2 h))

/-- Near the beads the filled manifold is the product with the ball. -/
theorem exists_mem_fillMember_iff_ball : ∃ ε : (Fin 3 → ℝ) × ExtSimplex l → ℝ,
    ContinuousOn ε (boxFamily p.1.1) ∧ (∀ q ∈ boxFamily p.1.1, 0 < ε q ∧ ε q ≤ 1) ∧
      ∀ z : FramedGraph l, z.1.1.1 0 < ε z.1.1.2 →
        (z ∈ fillMember p β ↔ z ∈ levelProduct Fin.val ballEquation ballFrame (p.1.2 3 β)) := by
  obtain ⟨ε, hc, hpos, hε⟩ := p.2.cones.2 2 0 β
  obtain ⟨ε', hc', hpos', hε'⟩ := p.2.cones.2 2 2 β
  refine ⟨fun q => min (min (ε q) (ε' q)) 1,
    ContinuousOn.inf (ContinuousOn.inf hc hc') continuousOn_const, fun q hq =>
    ⟨lt_min (lt_min (hpos q hq) (hpos' q hq)) one_pos, min_le_right _ _⟩, fun z h0 => ?_⟩
  obtain ⟨h1, h3⟩ := lt_min_iff.1 h0
  obtain ⟨h1, h2⟩ := lt_min_iff.1 h1
  have hb : ∀ z ∈ p.1.2 3 β, ∀ i < 7, z.1.1.1 i = 0 := fun z hz i hi =>
    bead_coordinates p β hz hi
  have key : 0 ≤ z.1.1.1 0 → 0 ≤ z.1.1.1 1 → (z ∈ strandComplement (p.1.2 0 β) ↔
      z ∈ levelProduct Fin.val ballEquation ballFrame (p.1.2 3 β)) := fun h h' =>
    (hε _ h1).trans (mem_levelProduct_ball_iff_of_nonneg s t hb h h3 h').symm
  have key' : 0 ≤ z.1.1.1 0 → z.1.1.1 1 ≤ 0 →
      (z ∈ levelProduct ![1, 2, 3, 4] capEquation capFrame (p.1.2 2 β) ↔
        z ∈ levelProduct Fin.val ballEquation ballFrame (p.1.2 3 β)) := fun h h' => by
    refine Iff.trans ?_ (mem_levelProduct_ball_iff_of_nonpos s t hb h h3 h').symm
    have e : ∀ (y : StratumGraph 3 2 V l) (v : Fin 4 → ℝ),
        z.1.1 = (y.1.1.1 + extend ![1, 2, 3, 4] v 0, y.1.1.2) →
          (y ∈ p.1.2 2 β ↔ y ∈ (strandDatum s t).toShape.coneGraph 2 2 (p.1.2 3 β)) :=
      fun y v hy => hε' y (by
        rw [hy] at h2
        show y.1.1.1 0 < ε' y.1.1.2
        have h4 : (extend ![1, 2, 3, 4] v 0 : ℕ → ℝ) 0 = 0 := extend_apply' _ _ _ (by decide)
        simpa [h4] using h2)
    exact ⟨fun ⟨y, hy, v, u, hv, hu, e1, e2⟩ => ⟨y, (e y v e1).1 hy, v, u, hv, hu, e1, e2⟩,
      fun ⟨y, hy, v, u, hv, hu, e1, e2⟩ => ⟨y, (e y v e1).2 hy, v, u, hv, hu, e1, e2⟩⟩
  constructor
  · rintro ((h | h) | h)
    · exact (key ((p.2.strata 0).radial_nonneg h (by norm_num))
        ((p.2.strata 0).radial_nonneg h (by norm_num))).1 h
    · obtain ⟨⟨y, hy, v, u, hv, hu, e1, e2⟩, h'⟩ := h
      refine (key' ?_ h').1 ⟨y, hy, v, u, hv, hu, e1, e2⟩
      rw [e1]
      have h4 : (extend ![1, 2, 3, 4] v 0 : ℕ → ℝ) 0 = 0 := extend_apply' _ _ _ (by decide)
      have h5 := (p.2.strata 2).radial_nonneg hy (show 0 < 3 - 2 by norm_num)
      simpa [h4] using h5
    · exact h.1
  · intro h
    rcases le_total (z.1.1.1 0) 0 with h4 | h4
    · exact Or.inr ⟨h, h4⟩
    · rcases le_total (z.1.1.1 1) 0 with h5 | h5
      · exact Or.inl (Or.inr ⟨(key' h4 h5).2 h, h5⟩)
      · exact Or.inl (Or.inl ((key h4 h5).2 h))

/-- The filled members lie over the box of the tuple. -/
theorem fillMember_subset_box {z : FramedGraph l} (hz : z ∈ fillMember p β) :
    z.1.1.2 ∈ boxFamily p.1.1 := by
  rcases hz with (h | ⟨⟨y, hy, v, u, -, -, e, -⟩, -⟩) | ⟨⟨y, hy, v, u, -, -, e, -⟩, -⟩
  · exact p.subset_box 0 β h
  · rw [e]
    exact p.subset_box 2 β hy
  · rw [e]
    exact p.subset_box 3 β hy

/-- Different members of a tuple are filled to disjoint bordisms. -/
theorem disjoint_support_fillMember {β β' : Fin m} (hne : β ≠ β') :
    Disjoint (FramedGraph.support (fillMember p β)) (FramedGraph.support (fillMember p β')) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
  have e : z'.1.1 = z.1.1 := e
  obtain ⟨ε₂, -, l₂, m₂⟩ := exists_mem_fillMember_iff_cap p β
  obtain ⟨ε₃, -, l₃, m₃⟩ := exists_mem_fillMember_iff_ball p β
  obtain ⟨ε₂', -, l₂', m₂'⟩ := exists_mem_fillMember_iff_cap p β'
  obtain ⟨ε₃', -, l₃', m₃'⟩ := exists_mem_fillMember_iff_ball p β'
  have hq := fillMember_subset_box p β hz
  by_cases h0 : z.1.1.1 0 < min (ε₃ z.1.1.2) (ε₃' z.1.1.2)
  · obtain ⟨h1, h2⟩ := lt_min_iff.1 h0
    obtain ⟨y, hy, y', hy', he⟩ := levelProduct_fst_unique
      (fun y hy i => bead_coordinates p β hy i.2) (fun y hy i => bead_coordinates p β' hy i.2)
      ((m₃ z h1).1 hz) ((m₃' z' (by rwa [e])).1 hz') e
    exact (p.2.strata 3).fst_ne hne hy hy' he
  have hpos0 := (lt_min (l₃ _ hq).1 (l₃' _ hq).1).trans_le (not_lt.1 h0)
  by_cases h1 : z.1.1.1 1 < min (ε₂ z.1.1.2) (ε₂' z.1.1.2)
  · obtain ⟨h1, h2⟩ := lt_min_iff.1 h1
    obtain ⟨y, hy, y', hy', he⟩ := levelProduct_fst_unique
      (fun y hy i => strand_coordinates p β hy i) (fun y hy i => strand_coordinates p β' hy i)
      ((m₂ z hpos0 h1).1 hz) ((m₂' z' (by rwa [e]) (by rwa [e])).1 hz') e
    exact (p.2.strata 2).fst_ne hne hy hy' he
  have hpos1 := (lt_min (l₂ _ hq).1 (l₂' _ hq).1).trans_le (not_lt.1 h1)
  exact (p.2.strata 0).fst_ne hne ((mem_fillMember_iff_regular p β hpos0 hpos1).1 hz)
    ((mem_fillMember_iff_regular p β' (by rwa [e]) (by rwa [e])).1 hz') e.symm

/-- The framed bordisms that a tuple of disjoint framed three-manifolds with strands and beads
becomes when these are filled. -/
def fillTuple : FramedTuple m K l :=
  ⟨(p.1.1, fillMember p), exists_strSimplex_fillGraph (p.2.strata 0) (p.2.strata 2) (p.2.strata 3)
      (fun β _ hz i => strand_coordinates p β hz i) (fun β _ hz i => bead_coordinates p β hz i.2)
      (fun β _ hz => wall_pos p β hz) (exists_mem_fillMember_iff_cap p)
      (exists_mem_fillMember_iff_ball p),
    fun _ _ hne => disjoint_support_fillMember p hne⟩

end Local

end CobordismSingularities
