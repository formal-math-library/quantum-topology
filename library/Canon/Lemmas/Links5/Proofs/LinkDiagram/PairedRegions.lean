/-
The numbered diagrams which are link diagrams.
-/
import Canon.Lemmas.Links5.Proofs.LinkDiagram.MoveRegions

/-!
# Numbered diagrams of links

In a link diagram the regions of the lower circles pair the basepoints of the two kinds, and so do
those of the upper circles; the cycles of the two pairings are the components of the link.  A
numbered diagram with this property is the numbering of a link diagram, and moves keep the property.

## Main definitions

* `Links5.IsPaired`: the regions pair the basepoints along the components.

## Main results

* `Links5.isPaired_numbered`, `Links5.IsPaired.exists_isNumbering`: these are the link diagrams.
* `Links5.IsPaired.of_isMove`: moves keep them.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Links5

open FloerAnalysis FloerAnalysis.Link FloerAnalysis.BP Published5

variable {l k : ℕ}

/-- A map which moves the points of one orbit step inside the cycles of `q` carries the cycles of
`p` into cycles of `q`. -/
theorem sameCycle_map {X Y : Type*} {p : Equiv.Perm X} {q : Equiv.Perm Y} {f : X → Y}
    (h : ∀ x, q.SameCycle (f x) (f (p x))) {x y : X} (hxy : p.SameCycle x y) :
    q.SameCycle (f x) (f y) := by
  obtain ⟨n, rfl⟩ := hxy
  induction n using Int.induction_on with
  | zero => exact .refl _ _
  | succ n ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact ih.trans (h _)
  | pred n ih =>
    have := h ((p ^ (-(n : ℤ) - 1)) x)
    rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel] at this
    exact ih.trans this.symm

/-- Conjugate permutations have corresponding cycles. -/
theorem sameCycle_iff_of_conj {X Y : Type*} {p : Equiv.Perm X} {q : Equiv.Perm Y} (e : X ≃ Y)
    (h : ∀ x, e (p x) = q (e x)) {x y : X} : p.SameCycle x y ↔ q.SameCycle (e x) (e y) := by
  refine ⟨sameCycle_map fun x => ⟨1, by rw [zpow_one, h]⟩, fun hxy => ?_⟩
  have := sameCycle_map (f := e.symm) (p := q) (q := p) (fun y => ⟨1, by
    rw [zpow_one, Equiv.eq_symm_apply, h, e.apply_symm_apply]⟩) hxy
  simpa using this

/-- The further points of a numbered diagram are off the circles and apart from the basepoints, and
the regions pair them with the basepoints along the components of a link. -/
structure IsPaired (P : LinkPointed k) (comp : Fin k → Fin l) : Prop where
  /-- The further points are off the circles. -/
  z_notMem : ∀ i, P.z i ∉ (⋃ i, range (P.D.lower i)) ∪ ⋃ j, range (P.D.upper j)
  /-- No further point is a basepoint. -/
  z_ne_w : ∀ i j, P.z i ≠ P.w j
  /-- Every component has basepoints. -/
  surjective : Surjective comp
  /-- Lower and upper regions pair basepoints with further points, and the cycles of the two
  pairings are the components. -/
  pairs : ∃ lam ups : Equiv.Perm (Fin k),
    (∀ i, InRegion P P.D.lower i (lam i)) ∧ (∀ i, comp (lam i) = comp i) ∧
      (∀ i, InRegion P P.D.upper i (ups i)) ∧
      ∀ i j, comp i = comp j ↔ (lam⁻¹ * ups).SameCycle i j

/-- Numberings of link diagrams are paired. -/
theorem isPaired_numbered (P : LinkDiagram l) {σ τ : Fin k ≃ Fin P.k}
    (h : P.component ∘ σ = P.component ∘ τ) : IsPaired (numbered P σ τ) (P.component ∘ σ) := by
  obtain ⟨ν, hν, hc⟩ := P.upper_pair
  refine ⟨fun i => P.z_notMem _, fun i j hij => ?_, P.component_surjective.comp σ.surjective,
    σ.trans τ.symm, (σ.trans ν).trans τ.symm, fun i => ?_, fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · have hij' : P.z (τ i) = P.w (σ j) := hij
    have h1 := P.lower_pair (τ i)
    rw [hij'] at h1
    have hw : P.w (τ i) ∈ (⋃ i, range (P.lower i))ᶜ := fun h => P.w_notMem _ (Or.inl h)
    have := (P.lower_component _ hw).unique h1 (mem_connectedComponentIn hw)
    exact P.z_ne_w _ (hij'.trans (congrArg P.w this))
  · show P.z (τ (τ.symm (σ i))) ∈ _
    rw [τ.apply_symm_apply]
    exact P.lower_pair _
  · have := congrFun h (τ.symm (σ i))
    exact this.trans (congrArg P.component (τ.apply_symm_apply _))
  · show P.z (τ (τ.symm (ν (σ i)))) ∈ _
    rw [τ.apply_symm_apply]
    exact hν _
  · refine (hc (σ i) (σ j)).trans (sameCycle_iff_of_conj σ fun x => ?_).symm
    show σ ((σ.trans τ.symm).symm (τ.symm (ν (σ x)))) = ν (σ x)
    simp

/-- **Paired diagrams are link diagrams.**  A numbered diagram whose regions pair the basepoints
with the further points along the components is the numbering of a link diagram. -/
theorem IsPaired.exists_isNumbering {P : LinkPointed k} {comp : Fin k → Fin l}
    (h : IsPaired P comp) : ∃ Q : LinkDiagram l, IsNumbering ⟨k, P, comp⟩ Q := by
  obtain ⟨lam, ups, hl, hlc, hu, hc⟩ := h.pairs
  have hκ : ∀ i, P.D.w i ∈ range P.w := fun i => P.range_w.symm ▸ mem_range_self i
  choose κ₀ hκ₀ using hκ
  have hbij : Bijective κ₀ := ⟨fun i j hij => P.D.w_injective (by rw [← hκ₀, ← hκ₀, hij]),
    fun j => by
      obtain ⟨i, hi⟩ := P.range_w ▸ mem_range_self j
      exact ⟨i, P.w_injective ((hκ₀ i).trans hi)⟩⟩
  set κ : Fin P.D.k ≃ Fin k := Equiv.ofBijective κ₀ hbij
  have hκ : ∀ i, P.w (κ i) = P.D.w i := hκ₀
  let Q : LinkDiagram l :=
    { toPointedDiagram := P.D
      z := fun i => P.z (lam (κ i))
      component := comp ∘ κ
      z_ne_w := fun i => hκ i ▸ h.z_ne_w _ _
      z_notMem := fun i => h.z_notMem _
      lower_pair := fun i => hκ i ▸ hl (κ i)
      upper_pair := by
        refine ⟨κ.trans ((lam⁻¹ * ups).trans κ.symm), fun i => ?_, fun i j => ?_⟩
        · show P.z (lam (κ (κ.symm (lam.symm (ups (κ i)))))) ∈ _
          rw [κ.apply_symm_apply, lam.apply_symm_apply, ← hκ]
          exact hu _
        · exact (hc (κ i) (κ j)).trans (sameCycle_iff_of_conj κ fun x => κ.apply_symm_apply _).symm
      component_surjective := h.surjective.comp κ.surjective }
  refine ⟨Q, κ.symm, lam.symm.trans κ.symm, ?_, ?_, ?_⟩
  · have hw : P.w = P.D.w ∘ κ.symm := funext fun j => by
      rw [comp_apply, ← hκ, κ.apply_symm_apply]
    have hz : P.z = (fun i => P.z (lam (κ i))) ∘ lam.symm.trans κ.symm := funext fun j => by simp
    have key : ∀ (w z : Fin k → P.D.Surface) (h1 h2), P.w = w → P.z = z →
        P = ⟨P.D, w, z, h1, h2⟩ := by
      rintro _ _ _ _ rfl rfl
      rfl
    exact key _ _ _ _ hw hz
  · exact funext fun j => (congrArg comp (κ.apply_symm_apply j)).symm
  · refine funext fun j => ?_
    show comp j = comp (κ (κ.symm (lam.symm j)))
    rw [κ.apply_symm_apply, ← hlc (lam.symm j), lam.apply_symm_apply]

/-- A move keeps the further points apart from the basepoints. -/
theorem z_ne_w_of_isMove {P Q : LinkPointed k} (h : P.IsMove Q) {i j : Fin k}
    (hij : P.z i ≠ P.w j) : Q.z i ≠ Q.w j := by
  have key : ∀ {e : P.D.Surface → Q.D.Surface}, Injective e → P.Matches Q e → Q.z i ≠ Q.w j :=
    fun he hm h => hij (he ((hm i).2.trans (h.trans (hm j).1.symm)))
  rcases h with ⟨e, -, hm⟩ | ⟨e, hm, -⟩ | ⟨e, hm, -⟩ | h | h
  · exact key e.injective hm
  · exact key e.injective hm
  · exact key e.injective hm
  · obtain ⟨p, a, b, c, f, hp, -, hs, -, -, -, -, -, -, hm⟩ := h
    have hs' : ∀ x ∈ marked P, x ∈ f.source := fun x hx => by
      rw [hs]
      exact fun h => hp (h ▸ hx.elim (fun h => Or.inl (Or.inr h)) Or.inr)
    exact fun h => hij (f.injOn (hs' _ (z_mem_marked P i)) (hs' _ (w_mem_marked P j))
      ((hm i).2.trans (h.trans (hm j).1.symm)))
  · obtain ⟨p, a, b, c, f, -, -, -, -, -, -, -, -, -, hm⟩ := h
    exact fun h => hij ((hm i).2.symm.trans ((congrArg f h).trans (hm j).1))

/-- Moves keep the diagrams of links. -/
theorem IsPaired.of_isMove {P Q : LinkPointed k} {comp : Fin k → Fin l} (h : IsPaired P comp)
    (hm : P.IsMove Q) : IsPaired Q comp := by
  obtain ⟨h1, h2, h3⟩ := regions_of_isMove hm h.z_notMem
  obtain ⟨lam, ups, hl, hlc, hu, hc⟩ := h.pairs
  exact ⟨h1, fun i j => z_ne_w_of_isMove hm (h.z_ne_w i j), h.surjective, lam, ups,
    fun i => h2 _ _ (hl i), hlc, fun i => h3 _ _ (hu i), hc⟩

end Links5
