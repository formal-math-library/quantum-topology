/-
Two isomorphisms in one choice permute the reflections alike and have one sign.
-/
import Canon.Lemmas.LowDimensionalTopology.BoundarySign.TorusPairing
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Relative
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.FixedPairing
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.RelativeVertex
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.StandardGraph

/-!
# A choice decides colours and signs

Two isomorphisms in one choice send a reflection at a vertex to conjugates of one element when
the member decides it.  When the even centraliser of the reflection is a closed surface group they
give it one pairing: either the centraliser fixes a vertex, where the place allows only inner
differences or the centraliser is the group of an end with a determinant of the choice, or it
acts on the fixed tree with stabilisers of infinite index and translated edges.

## Main definitions

* `LowDimensionalTopology.Refuter.IsDecidedMirror`, `LowDimensionalTopology.Refuter.InnerPlace`,
  `LowDimensionalTopology.Refuter.IsMirrorEnd`: what a choice decides at one vertex.

## Main results

* `LowDimensionalTopology.Refuter.isConj_of_inChoice`: colours.
* `LowDimensionalTopology.Refuter.cupPairing_eq_of_inChoice`: signs.
* `LowDimensionalTopology.Refuter.innerPlace_of_surface`: in genus two or more the place is inner.
-/

noncomputable section

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.GraphGroup LowDimensionalTopology.BoundarySign
open LowDimensionalTopology.ListedGroup Computability DihedralGroup

namespace LowDimensionalTopology.Refuter

variable {K K' : Type} [Group K] [Group K'] {n n' : ℕ} {D D' : Type}
  {Γ : GraphGroup K (Fin n) D} {Γ' : GraphGroup K' (Fin n') D'}
  {G : Fin n → Type} {G' : Fin n' → Type} [∀ v, Group (G v)] [∀ v, Group (G' v)]
  (X : MarkedGraph Γ G) (X' : MarkedGraph Γ' G') (T T' : EndsCode) (table : MemberTable)
  (lies : ∀ v w, ℕ → G v ≃* G' w → Prop)

/-- A reflection whose image every member decides: it is conjugate to a listed mirror or into an
annular end, or it is the only reflection of its vertex up to conjugation. -/
def IsDecidedMirror (v : Fin n) (m : G v) : Prop :=
  ((v : ℕ) ∉ T.2.1 ∧ ∃ j ∈ (X.vertex v).mirrors, IsConj ((X.vertex v).mirror j) m) ∨
    ((v : ℕ) ∉ T.2.1 ∧ ∃ e ∈ (X.vertex v).ends, ((X.vertex v).mark e).isRight ∧
      ∃ k ∈ ((X.vertex v).mark e).range, IsConj k m) ∨
    ((X.vertex v).parity m = Multiplicative.ofAdd 1 ∧ m * m = 1 ∧
      ∀ m', (X.vertex v).parity m' = Multiplicative.ofAdd 1 → m' * m' = 1 → IsConj m m')

/-- A place that allows only inner differences. -/
def InnerPlace (c : Choice) (v : Fin n) : Prop :=
  (v : ℕ) ∉ T.2.1 ∧ ∀ w : Fin n', c.1.getD v 0 = w →
    ∀ ψ ψ' σ σ' M M', lies v w (c.2.getD v 0) ψ → lies v w (c.2.getD v 0) ψ' →
      InMember (X.vertex v) (X'.vertex w) (memberAt table c v) ψ σ M →
      InMember (X.vertex v) (X'.vertex w) (memberAt table c v) ψ' σ' M' →
      KeepsParity (X.vertex v) (X'.vertex w) ψ → KeepsParity (X.vertex v) (X'.vertex w) ψ' →
        ∃ x, ∀ g, ψ' g = x * ψ g * x⁻¹

/-- A toral end that is conjugate to the even centraliser of a reflection decided by the members,
and is centralised by what normalises it. -/
def IsMirrorEnd (v : Fin n) (m : G v) : Prop :=
  IsDecidedMirror X T v m ∧ ∃ (e : ℕ) (ι : TorusEnd →* G v) (y : G v),
    ((v : ℕ) ∉ T.2.1 ∧ e ∈ (X.vertex v).ends ∨ ∃ d, Γ.src d = v ∧ X.num d = e) ∧
    (X.vertex v).mark e = .inl ι ∧ Function.Injective ι ∧
    (∀ z, y⁻¹ * z * y ∈ ι.range ↔ Commute z m ∧ (X.vertex v).parity z = 1) ∧
    ∀ q, (∀ z ∈ ι.range, q * z * q⁻¹ ∈ ι.range) → ∀ z ∈ ι.range, q * z * q⁻¹ = z

/-- **A conjugate of the subgroup of a dart at a rigid vertex in one at that vertex is the same,
by an element of it.** -/
theorem dart_eq_and_mem {V : Type} {Δ : GraphGroup K V D} {P : Subgroup Δ.Group} {small : Set V}
    {t : V → K} (h : Splitting.IsRigidGraph Δ P small t) {d d' : D} (hd : Δ.src d ∉ small)
    (hd' : Δ.src d' = Δ.src d) {g : K} (hg : g ∈ Δ.grp (Δ.src d))
    (hconj : ∀ a ∈ Δ.edge d, g⁻¹ * a * g ∈ Δ.edge d') : d = d' ∧ g ∈ Δ.edge d := by
  by_contra hne
  have hne' : d = d' → g ∉ Δ.edge d := fun e hm => hne ⟨e, hm⟩
  obtain ⟨a, b, ha, hb, haP, hbP, hind⟩ := h.noncyclic d
  obtain ⟨p, hp, i, hi⟩ := h.star d d' hd hd' g hg hne' a ha (hconj _ ha) haP
  obtain ⟨q, hq, j, hj⟩ := h.star d d' hd hd' g hg hne' b hb (hconj _ hb) hbP
  have he : a ^ ((p : ℤ) * j) = b ^ ((q : ℤ) * i) := Subtype.ext <| by
    rw [Subgroup.coe_zpow, Subgroup.coe_zpow, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast,
      hi, hj, ← zpow_mul, ← zpow_mul, mul_comm]
  have hj0 : j = 0 := (mul_eq_zero.1 (hind _ _ he).1).resolve_left (by omega)
  subst hj0
  have h1 : b ^ (q : ℤ) = a ^ (0 : ℤ) := Subtype.ext <| by
    rw [Subgroup.coe_zpow, Subgroup.coe_zpow, zpow_natCast, hj, zpow_zero, zpow_zero]
  have := (hind 0 q h1.symm).2
  omega

variable {X X' T T' table lies}

/-- **Where the relative automorphism is a conjugation on the end of a dart at a rigid vertex,
the two maps of the dart differ by an element of its subgroup.** -/
theorem exists_edge_element {P : Subgroup Γ.Group} {small : Set (Fin n)} {t : Fin n → K}
    (hrig : Splitting.IsRigidGraph Γ P small t) {I J : GraphGroup.Iso Γ Γ'}
    (hV : ∀ v, J.vertexEquiv v = I.vertexEquiv v) {ρ : ∀ v, G v ≃* G v}
    (hρ : IsRelative X I J ρ) {d : D} (hd : Γ.src d ∉ small)
    (hD : J.dartEquiv d = I.dartEquiv d) {w : G (Γ.src d)}
    (hw : ∀ z ∈ ((X.vertex _).mark (X.num d)).range, ρ (Γ.src d) z = w * z * w⁻¹) :
    ∃ p ∈ Γ'.edge (I.dartEquiv d), ∀ a (ha : a ∈ Γ.edge d),
      (J.conj d)⁻¹ * J.grpEquiv (Γ.src d) ⟨a, Γ.edge_le d ha⟩ * J.conj d =
        p * ((I.conj d)⁻¹ * I.grpEquiv (Γ.src d) ⟨a, Γ.edge_le d ha⟩ * I.conj d) * p⁻¹ := by
  set A : K' := (I.grpEquiv (Γ.src d) (X.equiv _ w) : K') with hA
  have hJ : ∀ a (ha : a ∈ Γ.edge d), (J.grpEquiv (Γ.src d) ⟨a, Γ.edge_le d ha⟩ : K') =
      A * I.grpEquiv (Γ.src d) ⟨a, Γ.edge_le d ha⟩ * A⁻¹ := fun a ha => by
    obtain ⟨y, hy⟩ := (X.equiv (Γ.src d)).surjective ⟨a, Γ.edge_le d ha⟩
    rw [← hy, ← hρ, hw y ((X.mem_range_mark rfl y).2 (by simp [MarkedGraph.incl, hy, ha])), hA]
    simp
  refine ⟨(J.conj d)⁻¹ * A * I.conj d, ?_, fun a ha => by rw [hJ a ha]; group⟩
  have hJc : J.conj d ∈ Γ'.grp (I.vertexEquiv (Γ.src d)) := hV _ ▸ J.conj_mem d
  obtain ⟨k, hk⟩ := (I.grpEquiv (Γ.src d)).surjective
    ⟨I.conj d * (J.conj d)⁻¹ * A, mul_mem (mul_mem (I.conj_mem d) (inv_mem hJc))
      (I.grpEquiv _ _).2⟩
  have hk' : (I.grpEquiv (Γ.src d) k : K') = I.conj d * (J.conj d)⁻¹ * A := congrArg Subtype.val hk
  have hnorm : ∀ a ∈ Γ.edge d, (k⁻¹ : K)⁻¹ * a * (k⁻¹ : K) ∈ Γ.edge d := fun a ha => by
    have h := (I.edge_iff d (k * ⟨a, Γ.edge_le d ha⟩ * k⁻¹)).2 ?_
    · simpa using h
    · have e : (I.conj d)⁻¹ * (I.grpEquiv (Γ.src d) (k * ⟨a, Γ.edge_le d ha⟩ * k⁻¹) : K') *
          I.conj d = (J.conj d)⁻¹ * J.grpEquiv (Γ.src d) ⟨a, Γ.edge_le d ha⟩ * J.conj d := by
        rw [hJ a ha, map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul,
          Subgroup.coe_inv, hk']
        group
      rw [e, ← hD]
      exact (J.edge_iff d ⟨a, Γ.edge_le d ha⟩).1 ha
  obtain ⟨-, hmem⟩ := dart_eq_and_mem hrig hd rfl (inv_mem k.2) hnorm
  have h := (I.edge_iff d k).1 (inv_mem_iff.1 hmem)
  rw [hk'] at h
  simpa [mul_assoc] using h

variable (hX : X.HasNumbers T) (htable : MarkedGraph.IsTable X X' T T' table lies) {c : Choice}
  (hc : c ∈ choices T T' table) {I J : GraphGroup.Iso Γ Γ'}
  (hI : MarkedGraph.InChoice X X' T table lies c I)
  (hJ : MarkedGraph.InChoice X X' T table lies c J)

section
include hX htable hc hI hJ

/-- A decided mirror goes to a conjugate. -/
theorem isConj_relative {ρ : ∀ v, G v ≃* G v} (hρ : IsRelative X I J ρ) {v : Fin n} {m : G v}
    (hm : IsDecidedMirror X T v m) : IsConj m (ρ v m) := by
  rcases hm with ⟨hv, j, hj, hjm⟩ | ⟨hv, e, he, hright, k, hk, hkm⟩ | ⟨hodd, hm2, huniq⟩
  · exact hjm.symm.trans ((hρ.isConj_mirror hX htable hc hI hJ hv hj).trans
      ((ρ v).toMonoidHom.map_isConj hjm))
  · obtain ⟨u, hu⟩ := hρ.exists_conj hX htable hc hI hJ hv he hright
    exact hkm.symm.trans ((isConj_iff.2 ⟨u, (hu k hk).symm⟩).trans
      ((ρ v).toMonoidHom.map_isConj hkm))
  · exact huniq _ ((hρ.keepsParity hI hJ v m).trans hodd) (by rw [← map_mul, hm2, map_one])

end

variable (e e' : Γ.Group ≃* Γ'.Group) (x x' : Fin n → Γ'.Group)
  (hx : ∀ v a, e (Γ.vert v a) = x v * Γ'.vert _ (I.grpEquiv v a) * (x v)⁻¹)
  (hx' : ∀ v a, e' (Γ.vert v a) = x' v * Γ'.vert _ (J.grpEquiv v a) * (x' v)⁻¹)

include hI hJ hx hx' in
/-- The relative automorphism of the groups on a vertex group. -/
theorem trans_symm_vert {ρ : ∀ v, G v ≃* G v} (hρ : IsRelative X I J ρ) (v : Fin n) (y : G v) :
    (e'.trans e.symm) (Γ.vert v (X.equiv v y)) = e.symm (x' v * (x v)⁻¹) *
      Γ.vert v (X.equiv v (ρ v y)) * (e.symm (x' v * (x v)⁻¹))⁻¹ := by
  apply e.injective
  simp only [MulEquiv.trans_apply, map_mul, map_inv, e.apply_symm_apply, hx, hx']
  rw [GraphGroup.vert_congr (a := J.grpEquiv v (X.equiv v y))
    (b := I.grpEquiv v (X.equiv v (ρ v y))) (vertexEquiv_eq hI hJ v) (hρ v y).symm]
  group

include hX htable hc hI hJ hx hx'

/-- **Colours: a decided reflection has one image up to conjugation.** -/
theorem isConj_of_inChoice {v : Fin n} {m : G v} (hm : IsDecidedMirror X T v m) :
    IsConj (e (Γ.vert v (X.equiv v m))) (e' (Γ.vert v (X.equiv v m))) := by
  obtain ⟨ρ, hρ⟩ := exists_isRelative X (vertexEquiv_eq hI hJ)
  have h1 := ((Γ.vert v).comp (X.equiv v).toMonoidHom).map_isConj
    (isConj_relative hX htable hc hI hJ hρ hm)
  have h2 : IsConj (Γ.vert v (X.equiv v m))
      ((e'.trans e.symm) (Γ.vert v (X.equiv v m))) := by
    rw [trans_symm_vert hI hJ e e' x x' hx hx' hρ]
    exact h1.trans (isConj_iff.2 ⟨_, rfl⟩)
  simpa using e.toMonoidHom.map_isConj h2

/-- **Signs: two isomorphisms in one choice give a reflection with a surface group one
pairing.** -/
theorem cupPairing_eq_of_inChoice {χ : Γ.Group →* Multiplicative (ZMod 2)}
    {χ' : Γ'.Group →* Multiplicative (ZMod 2)} {small : Set (Fin n)} {t : Fin n → K}
    (hrig : Splitting.IsRigidGraph Γ χ.ker small t)
    (hpar : ∀ v y, χ (Γ.vert v (X.equiv v y)) = (X.vertex v).parity y)
    (heven : ∀ d, IsEvenEnd (X.vertex (Γ.src d)).parity ((X.vertex _).mark (X.num d)))
    (habs : ∀ v : Fin n, (v : ℕ) ∈ T.2.1 → v ∈ small)
    (hxd : ∀ d, e (Γ.dart d) = x (Γ.src d) * I.dartValue d * (x (Γ.tgt d))⁻¹)
    (hxd' : ∀ d, e' (Γ.dart d) = x' (Γ.src d) * J.dartValue d * (x' (Γ.tgt d))⁻¹)
    {r : Γ.Group} (hr : χ r = Multiplicative.ofAdd 1) (hr2 : r * r = 1) {x₀ : Γ.Vertex}
    (hx₀ : r • x₀ = x₀) {r' z z' : Γ'.Group} (hr' : χ' r' = Multiplicative.ofAdd 1)
    (hr'2 : r' * r' = 1) (he : e r = z * r' * z⁻¹) (he' : e' r = z' * r' * z'⁻¹)
    (b b' : ↥(evenCentralizer χ r) →* ↥(evenCentralizer χ' r'))
    (hb : ∀ g, (b g : Γ'.Group) = z⁻¹ * e g * z * parityFix χ' r' (z⁻¹ * e g * z))
    (hb' : ∀ g, (b' g : Γ'.Group) = z'⁻¹ * e' g * z' * parityFix χ' r' (z'⁻¹ * e' g * z'))
    {g : ℕ} (eC : ↥(evenCentralizer χ r) ≃* PresentedGroup {Port.SurfaceWord.orientableWord g})
    (hfix : 0 < g → ∀ v (m : G v), (X.vertex v).parity m = Multiplicative.ofAdd 1 → m * m = 1 →
      Nonempty (↥(Subgroup.centralizer {m} ⊓ (X.vertex v).parity.ker) ≃*
        PresentedGroup {Port.SurfaceWord.orientableWord g}) →
      InnerPlace X X' T table lies c v ∨ IsMirrorEnd X T v m)
    {Tet U : List (List ℕ)} {s : List Bool} (h : boundsTest Tet s U = true)
    {l : ℕ → ℕ → ↥(evenCentralizer χ r)} (hl : IsLabelling U l)
    (f₁ f₂ : ↥(evenCentralizer χ' r') →* Multiplicative ℤ) :
    cupPairing Tet s U l (f₁.comp b') (f₂.comp b') =
      cupPairing Tet s U l (f₁.comp b) (f₂.comp b) := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have : Subsingleton (PresentedGroup {Port.SurfaceWord.orientableWord 0}) :=
      Function.Surjective.subsingleton (QuotientGroup.mk'_surjective
        (Subgroup.normalClosure {Port.SurfaceWord.orientableWord 0}))
    have : Subsingleton ↥(evenCentralizer χ r) := eC.toEquiv.subsingleton
    rw [show b' = b from MonoidHom.ext fun k => by
      rw [Subsingleton.elim k 1, map_one, map_one]]
  obtain ⟨ρ, hρ⟩ := exists_isRelative X (vertexEquiv_eq hI hJ)
  set α := e'.trans e.symm with hαdef
  set z₁ := e.symm (z' * z⁻¹) with hz₁
  have hz : α r = z₁ * r * z₁⁻¹ := by
    apply e.injective
    simp only [α, z₁, MulEquiv.trans_apply, map_mul, map_inv, e.apply_symm_apply, he, he']
    group
  obtain ⟨σ, hσ, -, -, hk⟩ := GraphGroup.Iso.exists_relative I J (vertexEquiv_eq hI hJ)
    (dartEquiv_eq hX htable hc hI hJ) e e' x x' hx hxd hx' hxd'
  have hinv : ∀ (k : Γ.Group) ⦃p q : Γ.Vertex⦄, Γ.tree.Adj p q → k • p = q → k • q ≠ p :=
    fun k _ _ hpq => Γ.smul_ne_of_adj k hpq
  obtain ⟨β, -, hβ, -⟩ := exists_fixedTreeMap χ hinv α σ hσ hr hr2 hz
  rw [restriction_eq_comp hr' hr'2 he b b' hb hb' β.toMonoidHom hβ, ← MonoidHom.comp_assoc,
    ← MonoidHom.comp_assoc]
  generalize f₁.comp b = φ₁
  generalize f₂.comp b = φ₂
  -- an edge fixed by the reflection is translated
  have hone : ∀ d, Γ.src d ∉ small → ∀ y : Γ.Group,
      r • (⟨Γ.src d, (y : Γ.Group)⟩ : Γ.Vertex) = ⟨Γ.src d, (y : Γ.Group)⟩ →
      r • (⟨Γ.tgt d, (y * Γ.dart d : Γ.Group)⟩ : Γ.Vertex) = ⟨Γ.tgt d, (y * Γ.dart d : Γ.Group)⟩ →
      ∃ k : Γ.Group, σ ⟨Γ.src d, (y : Γ.Group)⟩ = k • (⟨Γ.src d, (y : Γ.Group)⟩ : Γ.Vertex) ∧
        σ ⟨Γ.tgt d, (y * Γ.dart d : Γ.Group)⟩ =
          k • (⟨Γ.tgt d, (y * Γ.dart d : Γ.Group)⟩ : Γ.Vertex) ∧
        ∀ k' : Γ.Group, k' • (⟨Γ.src d, (y : Γ.Group)⟩ : Γ.Vertex) = ⟨Γ.src d, (y : Γ.Group)⟩ →
          k' • (⟨Γ.tgt d, (y * Γ.dart d : Γ.Group)⟩ : Γ.Vertex) =
            ⟨Γ.tgt d, (y * Γ.dart d : Γ.Group)⟩ → α k' = k * k' * k⁻¹ := by
    intro d hd y h1 h2
    obtain ⟨a, ha, har⟩ := Splitting.exists_of_fixed h1 h2
    obtain ⟨a, rfl⟩ := (X.equiv _).surjective a
    have hodd : (X.vertex _).parity a = Multiplicative.ofAdd 1 := by
      rw [← hpar, ← hr, har, map_mul, map_mul, map_inv, mul_comm (χ y), mul_inv_cancel_right]
    have hright : ((X.vertex (Γ.src d)).mark (X.num d)).isRight := by
      rcases hm : (X.vertex (Γ.src d)).mark (X.num d) with ι | ι
      · have hz' := heven d
        rw [hm] at hz'
        have := (X.mem_range_mark rfl a).2 ha
        rw [hm] at this
        obtain ⟨u, rfl⟩ := this
        exact absurd ((hz' u).symm.trans hodd) (by decide)
      · rfl
    obtain ⟨w, hw⟩ :=
      hρ.exists_conj hX htable hc hI hJ (fun hv => hd (habs _ hv)) (X.num_mem d) hright
    obtain ⟨p, hp, hpa⟩ := exists_edge_element hrig (vertexEquiv_eq hI hJ) hρ hd
      (dartEquiv_eq hX htable hc hI hJ d) hw
    exact hk d p hp hpa y
  have hedge : ∀ p q, Γ.tree.Adj p q → r • p = p → r • q = q → ∃ k : Γ.Group, σ p = k • p ∧
      σ q = k • q ∧ ∀ k', k' • p = p → k' • q = q → α k' = k * k' * k⁻¹ := by
    intro p q hpq hp hq
    obtain ⟨d, y, rfl, rfl⟩ := Γ.tree_adj_iff.1 hpq
    by_cases hd : Γ.src d ∈ small
    · obtain ⟨d₀, -, huniq, hne, -⟩ := hrig.small_dart _ hd
      obtain rfl := huniq d rfl
      have hsrc : (⟨Γ.tgt (Γ.rev d), (y * Γ.dart d * Γ.dart (Γ.rev d) : Γ.Group)⟩ : Γ.Vertex) =
          ⟨Γ.src d, (y : Γ.Group)⟩ := Γ.vertex_eq_iff.2 ⟨Γ.tgt_rev d, by simp [Γ.dart_rev]⟩
      obtain ⟨k, h1, h2, h3⟩ := hone (Γ.rev d) hne (y * Γ.dart d) hq (by rw [hsrc]; exact hp)
      rw [hsrc] at h2 h3
      exact ⟨k, h2, h1, fun k' hk₁ hk₂ => h3 k' hk₂ hk₁⟩
    · exact hone d hd y hp hq
  rcases exists_fixed_or_cupPairing_eq Γ.isTree_tree (fun k _ _ hpq => Γ.tree_adj_smul k hpq) hinv
    σ hσ hr hr2 hz β.toMonoidHom hβ hx₀ hedge eC h hl φ₁ φ₂ with ⟨⟨v, Y⟩, hY, hCY⟩ | hdone
  swap
  · exact hdone
  -- the centraliser fixes the coset of `Y`
  induction Y using QuotientGroup.induction_on with | H Y =>
  let ι₀ : G v →* Γ.Group := (MulAut.conj Y).toMonoidHom.comp
    ((Γ.vert v).comp (X.equiv v).toMonoidHom)
  have hι₀ : ∀ y, ι₀ y = Y * Γ.vert v (X.equiv v y) * Y⁻¹ := fun y => rfl
  have hinj : Function.Injective ι₀ :=
    (MulAut.conj Y).injective.comp ((Γ.vert_injective v).comp (X.equiv v).injective)
  have hmemv : ∀ k : Γ.Group, k • (⟨v, (Y : Γ.Group)⟩ : Γ.Vertex) = ⟨v, (Y : Γ.Group)⟩ →
      ∃ y, ι₀ y = k := fun k hk' => by
    obtain ⟨a, rfl⟩ := Splitting.smul_eq_iff.1 hk'
    obtain ⟨y, rfl⟩ := (X.equiv v).surjective a
    exact ⟨y, hι₀ y⟩
  obtain ⟨m, hm⟩ := hmemv r hY
  have hχ : ∀ y, χ (ι₀ y) = (X.vertex v).parity y := fun y => by
    rw [hι₀, map_mul, map_mul, map_inv, mul_comm (χ Y), mul_inv_cancel_right, hpar]
  let C₀ := Subgroup.centralizer {m} ⊓ (X.vertex v).parity.ker
  have hC₀ : ∀ y, y ∈ C₀ ↔ Commute y m ∧ (X.vertex v).parity y = 1 := fun y => by
    rw [Subgroup.mem_inf, Subgroup.mem_centralizer_iff, MonoidHom.mem_ker]
    simp [Commute, SemiconjBy, eq_comm]
  have hto : ∀ y ∈ C₀, ι₀ y ∈ evenCentralizer χ r := fun y hy => by
    obtain ⟨h1, h2⟩ := (hC₀ y).1 hy
    exact mem_evenCentralizer.2 ⟨by rw [← hm]; exact (h1.map ι₀).eq, (hχ y).trans h2⟩
  let θ₀ : C₀ →* ↥(evenCentralizer χ r) :=
    (ι₀.comp C₀.subtype).codRestrict _ fun y => hto y y.2
  have hθ₀ : Function.Bijective θ₀ := by
    refine ⟨fun p q hpq => Subtype.ext (hinj (congrArg Subtype.val hpq)), fun k => ?_⟩
    obtain ⟨y, hy⟩ := hmemv k (hCY k)
    obtain ⟨hk₁, hk₂⟩ := mem_evenCentralizer.1 k.2
    refine ⟨⟨y, (hC₀ y).2 ⟨?_, ?_⟩⟩, Subtype.ext hy⟩
    · apply hinj
      rw [map_mul, map_mul, hy, hm]
      exact hk₁
    · rw [← hχ, hy, hk₂]
  have hρv : ∀ y, α (ι₀ y) = α Y * e.symm (x' v * (x v)⁻¹) * Y⁻¹ * ι₀ (ρ v y) *
      (α Y * e.symm (x' v * (x v)⁻¹) * Y⁻¹)⁻¹ := fun y => by
    rw [hι₀, map_mul, map_mul, map_inv, trans_symm_vert hI hJ e e' x x' hx hx' hρ, hι₀]
    group
  have hmodd : (X.vertex v).parity m = Multiplicative.ofAdd 1 := by rw [← hχ, hm, hr]
  have hm2 : m * m = 1 := hinj (by rw [map_mul, hm, hr2, map_one])
  set k₀ := α Y * e.symm (x' v * (x v)⁻¹) * Y⁻¹
  rcases hfix hg v m hmodd hm2 ⟨(MulEquiv.ofBijective θ₀ hθ₀).trans eC⟩ with
    ⟨hv, hinner⟩ | ⟨hdec, end₀, ι', y₀, hend, hmark, hι'inj, hι'range, hι'self⟩
  · obtain ⟨w, hw⟩ := hρ.inner hI hJ hv (hinner _ (hI.vertex v))
    refine cupPairing_eq_of_conj hr hz β.toMonoidHom hβ (k₀ * ι₀ w) ?_
      (MonoidHom.id _) (fun k => ?_) h hl φ₁ φ₂
    · conv_lhs => rw [← hm, hρv, hw]
      rw [map_mul, map_mul, map_inv, hm]
      group
    · obtain ⟨y, hy⟩ := hmemv k (hCY k)
      rw [MonoidHom.id_apply, ← hy, hρv, hw, map_mul, map_mul, map_inv]
      group
  obtain ⟨u, hu⟩ := isConj_iff.1 (isConj_relative hX htable hc hI hJ hρ hdec)
  obtain ⟨w', N, hN, hw'⟩ := hρ.exists_det_one hX htable hc hI hJ hend hmark
  -- the conjugate of the end is the centraliser
  let ι := (MulAut.conj y₀).toMonoidHom.comp ι'
  have hιapply : ∀ y, ι y = y₀ * ι' y * y₀⁻¹ := fun y => rfl
  have hmem : ∀ z, z ∈ ι.range ↔ y₀⁻¹ * z * y₀ ∈ ι'.range := fun z =>
    ⟨fun ⟨y, hy⟩ => ⟨y, by rw [← hy, hιapply]; group⟩,
      fun ⟨y, hy⟩ => ⟨y, by rw [hιapply, hy]; group⟩⟩
  have hιinj : Function.Injective ι := (MulAut.conj y₀).injective.comp hι'inj
  have hιrange : ∀ z, z ∈ ι.range ↔ Commute z m ∧ (X.vertex v).parity z = 1 := fun z =>
    (hmem z).trans (hι'range z)
  have hself : ∀ q, (∀ z ∈ ι.range, q * z * q⁻¹ ∈ ι.range) →
      ∀ z ∈ ι.range, q * z * q⁻¹ = z := fun q hq z hz => by
    have hq' : ∀ a ∈ ι'.range, y₀⁻¹ * q * y₀ * a * (y₀⁻¹ * q * y₀)⁻¹ ∈ ι'.range := fun a ha => by
      have := (hmem _).1 (hq (y₀ * a * y₀⁻¹) ((hmem _).2 (by simpa [mul_assoc] using ha)))
      convert this using 1
      group
    have := hι'self _ hq' _ ((hmem z).1 hz)
    calc q * z * q⁻¹ = y₀ * (y₀⁻¹ * q * y₀ * (y₀⁻¹ * z * y₀) * (y₀⁻¹ * q * y₀)⁻¹) * y₀⁻¹ := by
          group
      _ = y₀ * (y₀⁻¹ * z * y₀) * y₀⁻¹ := by rw [this]
      _ = z := by group
  set w := ρ v y₀ * w' * y₀⁻¹
  have hw : ∀ y, ρ v (ι y) = w * ι (torusMap N y) * w⁻¹ := fun y => by
    rw [hιapply, hιapply, map_mul, map_mul, map_inv, hw']
    simp only [w]
    group
  have hbij : Function.Bijective (torusMap N) :=
    (bijective_torusMap_iff N).2 (by rw [hN]; exact isUnit_one)
  -- the matrix acts followed by the conjugation that moves the mirror
  have hu' : ∀ y, ρ v (ι y) = u * ι (torusMap N y) * u⁻¹ := by
    have hq : ∀ k ∈ ι.range, u⁻¹ * w * k * (u⁻¹ * w)⁻¹ ∈ ι.range := by
      rintro _ ⟨y, rfl⟩
      obtain ⟨y, rfl⟩ := hbij.2 y
      rw [show u⁻¹ * w * ι (torusMap N y) * (u⁻¹ * w)⁻¹ = u⁻¹ * ρ v (ι y) * u by rw [hw]; group]
      obtain ⟨h1, h2⟩ := (hιrange _).1 ⟨y, rfl⟩
      refine (hιrange _).2 ⟨?_, ?_⟩
      · have h3 := congrArg (ρ v) h1.eq
        rw [map_mul, map_mul, ← hu] at h3
        calc u⁻¹ * ρ v (ι y) * u * m = u⁻¹ * (ρ v (ι y) * (u * m * u⁻¹)) * u := by group
          _ = m * (u⁻¹ * ρ v (ι y) * u) := by rw [h3]; group
      · rw [map_mul, map_mul, map_inv, hρ.keepsParity hI hJ v, h2, mul_one, inv_mul_cancel]
    intro y
    have h4 := hself _ hq (ι (torusMap N y)) ⟨_, rfl⟩
    rw [hw]
    calc w * ι (torusMap N y) * w⁻¹ =
          u * (u⁻¹ * w * ι (torusMap N y) * (u⁻¹ * w)⁻¹) * u⁻¹ := by group
      _ = _ := by rw [h4]
  let ι₁ : TorusEnd ≃* ↥(evenCentralizer χ r) :=
    (MulEquiv.ofBijective (ι.codRestrict C₀ fun y => (hC₀ _).2 ((hιrange _).1 ⟨y, rfl⟩))
      ⟨fun p q hpq => hιinj (congrArg Subtype.val hpq), fun k => by
        obtain ⟨y, hy⟩ := (hιrange k.1).2 ((hC₀ _).1 k.2)
        exact ⟨y, Subtype.ext hy⟩⟩).trans (MulEquiv.ofBijective θ₀ hθ₀)
  have hι₁ : ∀ y, (ι₁ y : Γ.Group) = ι₀ (ι y) := fun y => rfl
  let θ := ι₁.toMonoidHom.comp ((torusMap N).comp ι₁.symm.toMonoidHom)
  rw [cupPairing_eq_of_conj hr hz β.toMonoidHom hβ (k₀ * ι₀ u) ?_ θ (fun k => ?_) h hl φ₁ φ₂]
  · show cupPairing Tet s U (fun p q => ι₁.symm (l p q))
        ((φ₁.comp ι₁.toMonoidHom).comp (torusMap N))
          ((φ₂.comp ι₁.toMonoidHom).comp (torusMap N)) = _
    refine (cupPairing_comp_torusMap h (hl.map ι₁.symm.toMonoidHom) N _ _).trans ?_
    rw [hN, one_mul, cupPairing_comp]
    simp [MulEquiv.apply_symm_apply]
  · conv_lhs => rw [← hm, hρv, ← hu]
    rw [map_mul, map_mul, map_inv, hm]
    group
  · obtain ⟨y, rfl⟩ := ι₁.surjective k
    simp only [θ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, hι₁]
    rw [hρv, hu', map_mul, map_mul, map_inv]
    group

omit hX htable hc hI hJ hx hx'

/-- **In genus two or more the place of a vertex with such a centraliser is inner.** -/
theorem innerPlace_of_surface (hX : X.HasNumbers T)
    (htable : MarkedGraph.IsTable X X' T T' table lies) (hc : c ∈ choices T T' table)
    (hI : MarkedGraph.InChoice X X' T table lies c I) {v : Fin n} (hv : (v : ℕ) ∉ T.2.1) {m : G v}
    (hm : ∃ j ∈ (X.vertex v).mirrors, IsConj ((X.vertex v).mirror j) m) {g : ℕ} (hg : 2 ≤ g)
    (hsurface : Nonempty (↥(Subgroup.centralizer {m} ⊓ (X.vertex v).parity.ker) ≃*
      PresentedGroup {Port.SurfaceWord.orientableWord g})) :
    InnerPlace X X' T table lies c v := by
  obtain ⟨hmem, hlist⟩ := member_spec hX htable hc hI hv
  refine ⟨hv, fun w hw => ?_⟩
  obtain rfl : w = I.vertexEquiv v := Fin.ext (hw.symm.trans (hI.vertex v))
  refine (hlist.inner_or_small _ _ hmem).resolve_right fun hempty => ?_
  obtain ⟨j, hj, hjm⟩ := hm
  obtain ⟨u, hu⟩ := isConj_iff.1 hjm
  obtain ⟨eS⟩ := hsurface
  refine (hempty j hj g hg).false (MulEquiv.trans ?_ eS)
  refine ((MulAut.conj u).subgroupMap _).trans (MulEquiv.subgroupCongr (Subgroup.ext fun y => ?_))
  simp only [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_centralizer_iff,
    Set.mem_singleton_iff,
    forall_eq, MonoidHom.mem_ker, MonoidHom.coe_coe, MulAut.conj_apply]
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, by rw [map_mul, map_mul, h2, mul_one, map_inv, mul_inv_cancel]⟩
    rw [← hu]
    calc u * (X.vertex v).mirror j * u⁻¹ * (u * k * u⁻¹) =
          u * ((X.vertex v).mirror j * k) * u⁻¹ := by group
      _ = _ := by rw [h1]; group
  · rintro ⟨h1, h2⟩
    refine ⟨u⁻¹ * y * u, ⟨?_, by rw [map_mul, map_mul, h2, mul_one, map_inv, inv_mul_cancel]⟩,
      by group⟩
    rw [← hu] at h1
    calc (X.vertex v).mirror j * (u⁻¹ * y * u) =
          u⁻¹ * (u * (X.vertex v).mirror j * u⁻¹ * y) * u := by group
      _ = _ := by rw [h1]; group

end LowDimensionalTopology.Refuter
