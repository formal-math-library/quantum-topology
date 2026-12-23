/-
The faces along the two sides of an edge of a tree of pieces.
-/
import Canon.Lemmas.Kleinian.Gluing.Pairing.Flags
import Canon.Lemmas.Manifold3.Pattern.CutRegionTree
import Canon.Lemmas.Manifold3.Pattern.Step.EdgeTransfer
import Canon.Lemmas.Manifold3.Pattern.Step.FaceCusps

/-!
# The bent surfaces of the two sides of an edge have one pattern

The planes of a child along an edge are those of its new faces there and of the kept faces
orthogonal to them.  A new face corresponds to its mate and a half of a crossing face to the other
half, moved to the representative on the other side.  This respects adjacency, and tangency of two
neighbours of a new face is combinatorial: they have a further common neighbour and none with the
face.  So two choices of centres are matched, and the triangles at new faces have reversed signs.

## Main definitions and results

* `Manifold3.Pattern.TreeOfPieces.classPlanes`: the planes along an edge.
* `Manifold3.Pattern.TreeOfPieces.facesEquiv`: the correspondence.
* `Manifold3.Pattern.Realisation.inner_eq_neg_one_iff`: tangent neighbours of a face.
* `Manifold3.Pattern.TreeOfPieces.Representatives.isMatchedFrames`: the surfaces are matched.
* `Manifold3.Pattern.TreeOfPieces.Across.tripleSign_eq_neg`: the signs are reversed.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

open Set Hyperbolic Hyperbolic.UpperHalfSpace CoxeterExtension Kleinian.Gluing

noncomputable section

namespace Hyperbolic.RightAngledWalls

variable {ι κ : Type*} (P : RightAngledWalls ι)

/-- The family read along an injection. -/
def comap (f : κ → ι) (hf : Function.Injective f) : RightAngledWalls κ where
  wall i := P.wall (f i)
  inner_eq_zero_or_le i j h := P.inner_eq_zero_or_le (f i) (f j) (hf.ne h)
  base := P.base
  value_base_pos i := P.value_base_pos (f i)

/-- The point of tangency of two planes is in the closed chamber, on every plane orthogonal to
both. -/
theorem exists_ideal_of_tangent {a b : ι} (h : (P.wall a).inner (P.wall b) = -1) :
    ∃ q, (∀ i, 0 ≤ (P.wall i).idealValue q) ∧
      (P.wall a).idealValue q = 0 ∧ (P.wall b).idealValue q = 0 ∧
      ∀ i, (P.wall i).inner (P.wall a) = 0 → (P.wall i).inner (P.wall b) = 0 →
        (P.wall i).idealValue q = 0 := by
  set v : Fin 4 → ℝ := -((P.wall a).normalVector + (P.wall b).normalVector)
  have hv : ∀ i, lorentz (P.wall i).normalVector v =
      -((P.wall i).inner (P.wall a) + (P.wall i).inner (P.wall b)) := fun i => by
    simp only [v, map_neg, map_add, Wall.inner_eq_lorentz]
  have hvv : lorentz v v = 0 := by
    have ha := hv a
    have hb := hv b
    rw [Wall.inner_self, h] at ha
    rw [Wall.inner_self, Wall.inner_comm, h] at hb
    have : lorentz v v =
        -lorentz (P.wall a).normalVector v - lorentz (P.wall b).normalVector v := by
      conv_lhs => rw [show lorentz v = -(lorentz (P.wall a).normalVector +
        lorentz (P.wall b).normalVector) by simp only [v, map_neg, map_add]]
      simp only [LinearMap.neg_apply, LinearMap.add_apply]
      ring
    rw [this, ha, hb]
    ring
  have hneg : lorentz v (toHyperboloid P.base) < 0 := by
    have ha := P.value_base_pos a
    have hb := P.value_base_pos b
    rw [Wall.value_eq_lorentz] at ha hb
    simp only [v, map_neg, map_add, LinearMap.neg_apply, LinearMap.add_apply]
    linarith
  have h0 : 0 < v 0 := zero_lt_of_lorentz_neg hvv.le
    (by rw [lorentz_toHyperboloid_self]; norm_num) (toHyperboloid_zero_pos _).le hneg
  obtain ⟨c, hc, hvc⟩ := exists_smul_nullLift hvv h0
  have hval : ∀ i, c * (P.wall i).idealValue (nullPoint v) =
      -2 * ((P.wall i).inner (P.wall a) + (P.wall i).inner (P.wall b)) := fun i => by
    have hi := hv i
    rw [hvc, map_smul, smul_eq_mul] at hi
    rw [Wall.idealValue_eq_lorentz]
    linear_combination 2 * hi
  have hzero : ∀ i, (P.wall i).inner (P.wall a) + (P.wall i).inner (P.wall b) = 0 →
      (P.wall i).idealValue (nullPoint v) = 0 := fun i hi => by
    have := hval i
    rw [hi, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hc.ne'
  refine ⟨nullPoint v, fun i => ?_, hzero a ?_, hzero b ?_,
    fun i hia hib => hzero i (by rw [hia, hib, add_zero])⟩
  · by_cases hia : i = a
    · exact (hzero i (by rw [hia, Wall.inner_self, h]; norm_num)).ge
    by_cases hib : i = b
    · exact (hzero i (by rw [hib, Wall.inner_self, Wall.inner_comm, h]; norm_num)).ge
    refine nonneg_of_mul_nonneg_right ?_ hc
    rw [hval]
    rcases P.inner_eq_zero_or_le i a hia with h₁ | h₁ <;>
      rcases P.inner_eq_zero_or_le i b hib with h₂ | h₂ <;> linarith
  · rw [Wall.inner_self, h]; norm_num
  · rw [Wall.inner_self, Wall.inner_comm, h]; norm_num

end Hyperbolic.RightAngledWalls

namespace Kleinian.Gluing.Pairing

/-- Centres read along a bijection of the planes. -/
theorem IsFrame.comap {ι κ : Type*} {P : RightAngledWalls ι} {A : Set ι} {C : ι → Fin 4 → ℝ}
    (h : IsFrame P A C) (e : κ ≃ ι) :
    IsFrame (P.comap e e.injective) (e ⁻¹' A) (C ∘ e) where
  locallyFinite c R := (h.locallyFinite c R).preimage e.injective.injOn
  centre_eq_zero n hn := h.centre_eq_zero _ hn
  centre_future n hn := h.centre_future _ hn
  centre_nonneg n hn i := h.centre_nonneg _ hn _
  centre_pos n hn a ha := h.centre_pos _ hn _ ha
  centre_only n hn hnull n' hn' hz := e.injective (h.centre_only _ hn hnull _ hn' hz)
  centre_bdd n hn := (h.centre_bdd _ hn).imp fun M hM a ha => hM _ ha
  ideal_cases n hn q hq hnq := by
    rcases h.ideal_cases _ hn q (fun i => by simpa [RightAngledWalls.comap] using hq (e.symm i))
      hnq with ⟨a, b, hna, hnb, hab, ha, hb⟩ | hc
    · exact .inl ⟨e.symm a, e.symm b,
        by simpa [IsOrth, RightAngledWalls.comap] using hna,
        by simpa [IsOrth, RightAngledWalls.comap] using hnb,
        by simpa [RightAngledWalls.comap] using hab,
        by simpa [RightAngledWalls.comap] using ha, by simpa [RightAngledWalls.comap] using hb⟩
    · exact .inr hc

end Kleinian.Gluing.Pairing

namespace Manifold3.Pattern

/-- The sign of three planes does not change when they are rotated. -/
theorem tripleSign_rotate (u v w : Wall) : tripleSign v w u = tripleSign u v w := by
  unfold tripleSign
  congr 1
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

namespace Realisation

variable {G F : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} (R : Realisation G D σ) {n : F}
  (htf : ∀ (g : G) (k : ℕ), k ≠ 0 → g ^ k = 1 → g = 1)
  (hfree : ∀ a, D.Adj n a → ∀ g : G, g • n = n → g • a = a → g = 1)
  (hcomm : ∀ g g' : G, g • n = n → g' • n = n → g * g' = g' * g)

include htf hfree hcomm in
/-- **Tangent neighbours of a face.**  Two neighbours of a face with commutative stabiliser moving
every neighbour are tangent exactly when they are different, not adjacent, have another common
neighbour and none adjacent to the face. -/
theorem inner_eq_neg_one_iff {a b : F} (hna : D.Adj n a) (hnb : D.Adj n b) :
    (R.wall a).inner (R.wall b) = -1 ↔ a ≠ b ∧ ¬ D.Adj a b ∧
      (∃ c, c ≠ n ∧ D.Adj a c ∧ D.Adj b c) ∧
      ∀ d, D.Adj n d → D.Adj a d → D.Adj b d → False := by
  constructor
  · intro h
    have hab : a ≠ b := fun e => by
      rw [e, Wall.inner_self] at h
      norm_num at h
    have hadj : ¬ D.Adj a b := fun e => by
      rw [R.inner_eq_zero a b e] at h
      norm_num at h
    obtain ⟨q, hq, ha, hb, hthrough⟩ := R.walls.exists_ideal_of_tangent h
    have hn : (R.wall n).idealValue q = 0 :=
      hthrough n (R.inner_eq_zero n a hna) (R.inner_eq_zero n b hnb)
    rcases R.exists_square_or_fixed_of_mem_face htf hfree hcomm hq hn with
      ⟨a₀, b₀, c₀, -, hac, hcb, -, hnc, -, -, -, -, hall⟩ | ⟨g, -, -, -, hno⟩
    · have hside : ∀ {x}, (R.wall x).idealValue q = 0 → D.Adj n x → x = a₀ ∨ x = b₀ :=
        fun {x} hx hnx => by
          rcases hall x hx with h' | h' | h' | h'
          · exact absurd h' hnx.ne'
          · exact .inl h'
          · exact .inr h'
          · have h0 := R.inner_eq_zero n x hnx
            rw [h', hnc] at h0
            norm_num at h0
      have hsame : ∀ {x}, x = a₀ ∨ x = b₀ → x = a ∨ x = b := fun {x} hx => by
        rcases hside ha hna with ea | ea <;> rcases hside hb hnb with eb | eb
        · exact absurd (ea.trans eb.symm) hab
        · exact hx.imp (fun h => h.trans ea.symm) fun h => h.trans eb.symm
        · exact hx.symm.imp (fun h => h.trans ea.symm) fun h => h.trans eb.symm
        · exact absurd (ea.trans eb.symm) hab
      refine ⟨hab, hadj, ⟨c₀, fun e => ?_, ?_, ?_⟩, fun d hnd had hbd => ?_⟩
      · rw [e, Wall.inner_self] at hnc
        norm_num at hnc
      · rcases hside ha hna with e | e <;> rw [e]
        exacts [hac, hcb.symm]
      · rcases hside hb hnb with e | e <;> rw [e]
        exacts [hac, hcb.symm]
      · have hd := hthrough d (R.inner_eq_zero d a had.symm) (R.inner_eq_zero d b hbd.symm)
        rcases hsame (hside hd hnd) with rfl | rfl
        exacts [had.ne rfl, hbd.ne rfl]
    · exact absurd ha (hno a hna)
  · rintro ⟨hab, hadj, ⟨c, hcn, hac, hbc⟩, hnone⟩
    exact (Wall.exists_idealValue_eq_zero_of_square (R.inner_eq_zero a n hna.symm)
      (R.inner_eq_zero n b hnb) (R.inner_eq_zero b c hbc) (R.inner_eq_zero c a hac.symm)
      (R.inner_le a b hab hadj) (R.inner_le n c hcn.symm fun h => hnone c h hac hbc)
      (R.value_base_pos a) (R.value_base_pos n) (R.value_base_pos b) (R.value_base_pos c)).1

end Realisation

namespace TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} [MulAction G V] [MulAction G K] [MulAction G N]
  {𝒯 : TreeOfPieces G D σ V K N}

/-- Opposite faces move with the group. -/
theorem opposite_smul (h : G) {e : V × V} {a b : K ⊕ N}
    (hab : Opposite 𝒯.kv 𝒯.old 𝒯.edge 𝒯.mate e a b) :
    Opposite 𝒯.kv 𝒯.old 𝒯.edge 𝒯.mate (h • e) (Sum.map (h • ·) (h • ·) a)
      (Sum.map (h • ·) (h • ·) b) := by
  rcases a with k | n <;> rcases b with k' | n' <;>
    simp only [Opposite, Sum.map_inl, Sum.map_inr] at hab ⊢
  · obtain ⟨h₁, h₂, h₃⟩ := hab
    exact ⟨by rw [𝒯.kv_smul, h₁]; rfl, by rw [𝒯.kv_smul, h₂]; rfl,
      by rw [𝒯.old_smul, 𝒯.old_smul, h₃]⟩
  · exact ⟨by rw [𝒯.edge_smul, hab.1], by rw [hab.2, 𝒯.mate_smul]⟩

/-- Being opposite is symmetric. -/
theorem opposite_swap {e : V × V} {a b : K ⊕ N}
    (hab : Opposite 𝒯.kv 𝒯.old 𝒯.edge 𝒯.mate e a b) :
    Opposite 𝒯.kv 𝒯.old 𝒯.edge 𝒯.mate e.swap b a := by
  rcases a with k | n <;> rcases b with k' | n' <;> simp only [Opposite] at hab ⊢
  · exact ⟨hab.2.1, hab.1, hab.2.2.symm⟩
  · exact ⟨by rw [hab.2, 𝒯.edge_mate, hab.1], by rw [hab.2, 𝒯.mate_mate]⟩

/-- A face has one opposite face. -/
theorem opposite_unique {e : V × V} {a b b' : K ⊕ N}
    (h : Opposite 𝒯.kv 𝒯.old 𝒯.edge 𝒯.mate e a b)
    (h' : Opposite 𝒯.kv 𝒯.old 𝒯.edge 𝒯.mate e a b') : b = b' := by
  rcases a with k | n <;> rcases b with l | m <;> rcases b' with l' | m' <;>
    simp only [Opposite] at h h'
  · rw [𝒯.old_injective (h.2.1.trans h'.2.1.symm) (h.2.2.trans h'.2.2.symm)]
  · rw [h.2, h'.2]

/-- Opposite faces are adjacent alike. -/
theorem adj_of_opposite {e : V × V} {a b a' b' : K ⊕ N}
    (ha : Opposite 𝒯.kv 𝒯.old 𝒯.edge 𝒯.mate e a a')
    (hb : Opposite 𝒯.kv 𝒯.old 𝒯.edge 𝒯.mate e b b') (h : 𝒯.D'.Adj a b) : 𝒯.D'.Adj a' b' := by
  have mixed : ∀ {k k' n}, 𝒯.D'.Adj (.inl k) (.inr n) → 𝒯.edge n = e → 𝒯.kv k' = e.2 →
      𝒯.old k' = 𝒯.old k → 𝒯.D'.Adj (.inl k') (.inr (𝒯.mate n)) := by
    intro k k' n h hn hk' ho
    obtain ⟨l, hl, hlo, hadj⟩ := 𝒯.adj_mate_old h
    rwa [𝒯.old_injective (hk'.trans ((congrArg Prod.snd hn).symm.trans hl.symm))
      (ho.trans hlo.symm)]
  rcases a with k | n <;> rcases a' with k' | n' <;> simp only [Opposite] at ha <;>
    rcases b with l | m <;> rcases b' with l' | m' <;> simp only [Opposite] at hb
  · rw [𝒯.adj_old (ha.2.1.trans hb.2.1.symm), ha.2.2, hb.2.2]
    exact (𝒯.adj_old (ha.1.trans hb.1.symm)).1 h
  · rw [hb.2]
    exact mixed h hb.1 ha.2.1 ha.2.2
  · rw [ha.2]
    exact (mixed h.symm ha.1 hb.2.1 hb.2.2).symm
  · rw [ha.2, hb.2]
    exact 𝒯.adj_mate h

variable (𝒯) in
/-- A face of the child at `x` and one of the child at `x'` are opposite across the edge to `y`,
crossed by `g`. -/
def Across (y : V) (g : G) {x x' : V} (a : 𝒯.Child x) (b : 𝒯.Child x') : Prop :=
  Opposite 𝒯.kv 𝒯.old 𝒯.edge 𝒯.mate (x, y) a.1 (Sum.map (g • ·) (g • ·) b.1)

variable (R : ∀ x, Realisation (MulAction.stabilizer G x) (𝒯.childGraph x) (𝒯.childSign x))

/-- The planes along an edge: of its new faces and of the kept faces orthogonal to them. -/
abbrev classPlanes (x y : V) : Set (𝒯.Child x) :=
  𝒯.edgeFaces x y ∪ (R x).walls.orthogonalPlanes (𝒯.keptFaces x) (𝒯.edgeFaces x y)

variable {x y x' y' : V} {g : G} {a b c n : 𝒯.Child x} {a' b' c' n' : 𝒯.Child x'}

/-- The child at a vertex moved twice. -/
theorem map_inv_map (g : G) (a : K ⊕ N) :
    Sum.map (g⁻¹ • ·) (g⁻¹ • ·) (Sum.map (g • ·) (g • ·) a) = a := by
  rcases a with k | m <;> simp

/-- The kept planes along an edge are those of the crossing faces. -/
theorem mem_classPlanes_iff (hxy : 𝒯.T.Adj x y) :
    a ∈ classPlanes R x y ↔ a ∈ 𝒯.edgeFaces x y ∨
      ∃ k, a.1 = .inl k ∧ 𝒯.old k ∈ 𝒯.parentFaces y := by
  rw [classPlanes, 𝒯.orthogonalPlanes_edgeFaces R hxy, mem_union]
  refine or_congr_right ⟨?_, fun ⟨k, hk, hky⟩ => ?_⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k.1, rfl, hk⟩
  · obtain ⟨a, hax⟩ := a
    obtain rfl : a = Sum.inl k := hk
    exact ⟨⟨k, hax⟩, hky, rfl⟩

/-- A neighbour of a new face is along its edge. -/
theorem mem_classPlanes_of_adj (hn : n ∈ 𝒯.edgeFaces x y) (h : (𝒯.childGraph x).Adj n a) :
    a ∈ classPlanes R x y := by
  obtain ⟨m, hm, he⟩ := hn
  rcases ha : a.1 with k | m'
  · exact .inr ⟨⟨k, ha⟩, n, ⟨m, hm, he⟩, (R x).inner_eq_zero n a h⟩
  · have h' : 𝒯.D'.Adj n.1 a.1 := h
    rw [hm, ha] at h'
    exact .inl ⟨m', ha, (𝒯.edge_eq_of_adj h').symm.trans he⟩

/-- A plane along an edge has an opposite one. -/
theorem exists_across (hxy : 𝒯.T.Adj x y) (hx : g • x' = y) (ha : a ∈ classPlanes R x y) :
    ∃ a' : 𝒯.Child x', 𝒯.Across y g a a' := by
  have hgy : g⁻¹ • y = x' := inv_smul_eq_iff.2 hx.symm
  rcases (mem_classPlanes_iff R hxy).1 ha with ⟨m, hm, he⟩ | ⟨k, hk, k', hk', ho⟩
  · refine ⟨⟨.inr (g⁻¹ • 𝒯.mate m), ?_⟩, ?_⟩
    · show (𝒯.edge (g⁻¹ • 𝒯.mate m)).1 = x'
      rw [𝒯.edge_smul, 𝒯.edge_mate, he]
      exact hgy
    · show Opposite _ _ _ _ (x, y) a.1 _
      rw [hm]
      exact ⟨he, smul_inv_smul g _⟩
  · refine ⟨⟨.inl (g⁻¹ • k'), ?_⟩, ?_⟩
    · show 𝒯.kv (g⁻¹ • k') = x'
      rw [𝒯.kv_smul, hk', hgy]
    · show Opposite _ _ _ _ (x, y) a.1 _
      rw [hk]
      refine ⟨?_, (congrArg _ (smul_inv_smul g k')).trans hk',
        (congrArg _ (smul_inv_smul g k')).trans ho⟩
      have := a.2
      rwa [hk] at this

namespace Across

/-- A face with an opposite one is along the edge. -/
theorem mem (hxy : 𝒯.T.Adj x y) (h : 𝒯.Across y g a a') : a ∈ classPlanes R x y := by
  refine (mem_classPlanes_iff R hxy).2 ?_
  rcases ha : a.1 with k | m <;> rcases ha' : a'.1 with k' | m' <;>
    simp only [Across, ha, ha', Opposite, Sum.map_inl, Sum.map_inr] at h
  · exact .inr ⟨k, rfl, g • k', h.2.1, h.2.2⟩
  · exact .inl ⟨m, ha, h.1⟩

/-- The opposite face of an opposite face, from the other side. -/
theorem symm (hx : g • x' = y) (hy : g • y' = x) (h : 𝒯.Across y g a a') :
    𝒯.Across y' g⁻¹ a' a := by
  have h' := opposite_smul g⁻¹ (opposite_swap h)
  rw [map_inv_map] at h'
  have he : g⁻¹ • ((x, y).swap) = (x', y') :=
    Prod.ext (inv_smul_eq_iff.2 hx.symm) (inv_smul_eq_iff.2 hy.symm)
  rwa [he] at h'

/-- There is one opposite face. -/
theorem right_unique (h : 𝒯.Across y g a a') (h' : 𝒯.Across y g a b') : a' = b' := by
  refine Subtype.ext ?_
  have e := congrArg (Sum.map (g⁻¹ • ·) (g⁻¹ • ·)) (opposite_unique h h')
  rwa [map_inv_map, map_inv_map] at e

/-- It is the opposite of one face. -/
theorem left_unique (hx : g • x' = y) (hy : g • y' = x) (h : 𝒯.Across y g a a')
    (h' : 𝒯.Across y g b a') : a = b :=
  (h.symm hx hy).right_unique (h'.symm hx hy)

/-- New faces are opposite new faces. -/
theorem mem_edgeFaces (hx : g • x' = y) (hy : g • y' = x) (h : 𝒯.Across y g a a')
    (ha : a ∈ 𝒯.edgeFaces x y) : a' ∈ 𝒯.edgeFaces x' y' := by
  obtain ⟨m, hm, he⟩ := ha
  rcases ha' : a'.1 with k' | m' <;>
    simp only [Across, hm, ha', Opposite, Sum.map_inl, Sum.map_inr] at h
  refine ⟨m', ha', ?_⟩
  rw [← inv_smul_smul g m', h.2, 𝒯.edge_smul, 𝒯.edge_mate, he]
  exact Prod.ext (inv_smul_eq_iff.2 hx.symm) (inv_smul_eq_iff.2 hy.symm)

/-- Opposite faces are adjacent alike. -/
theorem adj_iff (hx : g • x' = y) (hy : g • y' = x) (ha : 𝒯.Across y g a a')
    (hb : 𝒯.Across y g b b') :
    (𝒯.childGraph x).Adj a b ↔ (𝒯.childGraph x').Adj a' b' := by
  constructor
  · intro h
    have h' := 𝒯.adj'_smul g⁻¹ (adj_of_opposite ha hb h)
    rwa [map_inv_map, map_inv_map] at h'
  · intro h
    have h' := 𝒯.adj'_smul g⁻¹⁻¹ (adj_of_opposite (ha.symm hx hy) (hb.symm hx hy) h)
    rwa [map_inv_map, map_inv_map] at h'

/-- Opposite faces move alike under the symmetries of the edge. -/
theorem smul {γ : MulAction.stabilizer G x} {γ' : MulAction.stabilizer G x'}
    (hγy : (γ : G) • y = y) (hγ : (γ' : G) = g⁻¹ * γ * g) (h : 𝒯.Across y g a a') :
    𝒯.Across y g (γ • a) (γ' • a') := by
  have h' := opposite_smul (γ : G) h
  rw [show (γ : G) • (x, y) = (x, y) from Prod.ext γ.2 hγy] at h'
  show Opposite _ _ _ _ (x, y) (Sum.map ((γ : G) • ·) ((γ : G) • ·) a.1)
    (Sum.map (g • ·) (g • ·) (Sum.map ((γ' : G) • ·) ((γ' : G) • ·) a'.1))
  convert h' using 1
  rcases a'.1 with k | m <;> simp only [Sum.map_inl, Sum.map_inr, smul_smul, hγ, mul_assoc,
    mul_inv_cancel_left]

include R in
/-- Finitely many neighbours on one side give finitely many on the other. -/
theorem finite_neighborSet (hxy : 𝒯.T.Adj x y) (hx : g • x' = y) (hy : g • y' = x)
    (h : 𝒯.Across y g n n') (hn : n ∈ 𝒯.edgeFaces x y)
    (hfin : ((𝒯.childGraph x').neighborSet n').Finite) :
    ((𝒯.childGraph x).neighborSet n).Finite := by
  classical
  have hex : ∀ a, (𝒯.childGraph x).Adj n a → ∃ a' : 𝒯.Child x', 𝒯.Across y g a a' :=
    fun a ha => exists_across R hxy hx (mem_classPlanes_of_adj R hn ha)
  have : Nonempty (𝒯.Child x') := ⟨n'⟩
  choose! f hf using hex
  exact hfin.of_injOn (f := f) (fun a ha => (h.adj_iff hx hy (hf a ha)).1 ha)
    fun a ha b hb e => (hf a ha).left_unique hx hy (e ▸ hf b hb)

include R in
/-- A new face has infinitely many neighbours exactly when its opposite has. -/
theorem infinite_neighborSet_iff (hxy : 𝒯.T.Adj x y) (hx : g • x' = y) (hy : g • y' = x)
    (h : 𝒯.Across y g n n') (hn : n ∈ 𝒯.edgeFaces x y) :
    ((𝒯.childGraph x).neighborSet n).Infinite ↔ ((𝒯.childGraph x').neighborSet n').Infinite := by
  have hxy' : 𝒯.T.Adj x' y' := by
    have h₁ := 𝒯.adj_smul g⁻¹ hxy
    rw [inv_smul_eq_iff.2 hy.symm, inv_smul_eq_iff.2 hx.symm] at h₁
    exact h₁.symm
  refine ⟨fun hi hf => hi (h.finite_neighborSet R hxy hx hy hn hf), fun hi hf => hi ?_⟩
  exact (h.symm hx hy).finite_neighborSet R hxy' (inv_smul_eq_iff.2 hy.symm)
    (inv_smul_eq_iff.2 hx.symm) (h.mem_edgeFaces hx hy hn) hf

/-- Tangent neighbours of a new face are opposite tangent ones. -/
theorem inner_eq_neg_one (hxy : 𝒯.T.Adj x y) (hx : g • x' = y) (hy : g • y' = x)
    (hn : 𝒯.Across y g n n') (hne : n ∈ 𝒯.edgeFaces x y) (ha : 𝒯.Across y g a a')
    (hb : 𝒯.Across y g b b') (hna : (𝒯.childGraph x).Adj n a) (hnb : (𝒯.childGraph x).Adj n b)
    (h : ((R x).wall a).inner ((R x).wall b) = -1) :
    ((R x').wall a').inner ((R x').wall b') = -1 := by
  have tools : ∀ {x y : V} {n : 𝒯.Child x}, n ∈ 𝒯.edgeFaces x y →
      (∀ (g : MulAction.stabilizer G x) (k : ℕ), k ≠ 0 → g ^ k = 1 → g = 1) ∧
      (∀ a, (𝒯.childGraph x).Adj n a → ∀ g : MulAction.stabilizer G x,
        g • n = n → g • a = a → g = 1) ∧
      ∀ g g' : MulAction.stabilizer G x, g • n = n → g' • n = n → g * g' = g' * g := by
    intro x y n ⟨m, hm, _⟩
    have hfix : ∀ {g : MulAction.stabilizer G x}, g • n = n → (g : G) • m = m := fun {g} hg => by
      have := congrArg Subtype.val hg
      change Sum.map _ _ n.1 = n.1 at this
      rw [hm] at this
      exact Sum.inr_injective this
    refine ⟨fun g k hk hgk => Subtype.ext (𝒯.torsionFree g k hk (by
        simpa using congrArg Subtype.val hgk)), fun a hadj g hg hga => ?_,
      fun g g' hg hg' => Subtype.ext (𝒯.stabiliser_comm m g g' (hfix hg) (hfix hg'))⟩
    exact Subtype.ext (𝒯.free_adj m a.1 g (hm ▸ hadj) (hfix hg) (congrArg Subtype.val hga))
  have hne' := hn.mem_edgeFaces hx hy hne
  obtain ⟨t₁, t₂, t₃⟩ := tools hne
  obtain ⟨t₁', t₂', t₃'⟩ := tools hne'
  obtain ⟨hab, hadj, ⟨c, hcn, hac, hbc⟩, hnone⟩ :=
    ((R x).inner_eq_neg_one_iff t₁ t₂ t₃ hna hnb).1 h
  refine ((R x').inner_eq_neg_one_iff t₁' t₂' t₃' ((hn.adj_iff hx hy ha).1 hna)
    ((hn.adj_iff hx hy hb).1 hnb)).2 ⟨fun e => hab (ha.left_unique hx hy (e ▸ hb)),
      fun h' => hadj ((ha.adj_iff hx hy hb).2 h'), ?_, fun d' hnd had hbd => ?_⟩
  · obtain ⟨m, hm, he⟩ := hne
    have hopp : ∀ {a : 𝒯.Child x} {a' : 𝒯.Child x'}, 𝒯.Across y g a a' →
        Opposite 𝒯.kv 𝒯.old 𝒯.edge 𝒯.mate (𝒯.edge m) a.1 (Sum.map (g • ·) (g • ·) a'.1) :=
      fun h => he ▸ h
    obtain ⟨c₀, hc₀, hac₀, hbc₀⟩ := 𝒯.square_mate (n := m) (a := a.1) (b := b.1) (c := c.1)
      (hm ▸ hna) (hm ▸ hnb) (fun e => hab (Subtype.ext e)) hadj hac hbc
      (fun e => hcn (Subtype.ext (e.trans hm.symm))) (hopp ha) (hopp hb)
    have h₁ := 𝒯.adj'_smul g⁻¹ hac₀
    have h₂ := 𝒯.adj'_smul g⁻¹ hbc₀
    rw [map_inv_map] at h₁ h₂
    refine ⟨⟨Sum.map (g⁻¹ • ·) (g⁻¹ • ·) c₀, (𝒯.adj'_vertex h₁).symm.trans a'.2⟩, fun e => hc₀ ?_,
      h₁, h₂⟩
    have hgn : Sum.map (g • ·) (g • ·) n'.1 = Sum.inr (𝒯.mate m) :=
      opposite_unique hn (by rw [hm]; exact ⟨he, rfl⟩)
    rw [← hgn, ← congrArg Subtype.val e]
    rcases c₀ with k | i <;> simp
  · have hxy' : 𝒯.T.Adj x' y' := by
      have h₁ := 𝒯.adj_smul g⁻¹ hxy
      rw [inv_smul_eq_iff.2 hy.symm, inv_smul_eq_iff.2 hx.symm] at h₁
      exact h₁.symm
    have hx' : g⁻¹ • x = y' := inv_smul_eq_iff.2 hy.symm
    have hy' : g⁻¹ • y = x' := inv_smul_eq_iff.2 hx.symm
    obtain ⟨d, hd⟩ := exists_across R hxy' hx' (mem_classPlanes_of_adj R hne' hnd)
    have hd' : 𝒯.Across y g d d' := by
      have := hd.symm hx' hy'
      rwa [inv_inv] at this
    exact hnone d ((hn.adj_iff hx hy hd').2 hnd) ((ha.adj_iff hx hy hd').2 had)
      ((hb.adj_iff hx hy hd').2 hbd)

/-- **Opposite triangles at a new face have reversed signs.** -/
theorem tripleSign_eq_neg (hx : g • x' = y) (hy : g • y' = x) (ha : 𝒯.Across y g a a')
    (hb : 𝒯.Across y g b b') (hc : 𝒯.Across y g c c') (hab : (𝒯.childGraph x).Adj a b)
    (hbc : (𝒯.childGraph x).Adj b c) (hca : (𝒯.childGraph x).Adj c a)
    (hA : a ∈ 𝒯.edgeFaces x y ∨ b ∈ 𝒯.edgeFaces x y ∨ c ∈ 𝒯.edgeFaces x y) :
    tripleSign ((R x').wall a') ((R x').wall b') ((R x').wall c') =
      -tripleSign ((R x).wall a) ((R x).wall b) ((R x).wall c) := by
  have first : ∀ {a b c : 𝒯.Child x} {a' b' c' : 𝒯.Child x'}, a ∈ 𝒯.edgeFaces x y →
      𝒯.Across y g a a' → 𝒯.Across y g b b' → 𝒯.Across y g c c' →
      (𝒯.childGraph x).Adj a b → (𝒯.childGraph x).Adj b c → (𝒯.childGraph x).Adj c a →
      tripleSign ((R x').wall a') ((R x').wall b') ((R x').wall c') =
        -tripleSign ((R x).wall a) ((R x).wall b) ((R x).wall c) := by
    intro a b c a' b' c' ⟨m, hm, he⟩ ha hb hc hab hbc hca
    have hab' := (ha.adj_iff hx hy hb).1 hab
    have hbc' := (hb.adj_iff hx hy hc).1 hbc
    have hca' := (hc.adj_iff hx hy ha).1 hca
    rw [(R x).tripleSign_eq a b c hab hbc hca, (R x').tripleSign_eq a' b' c' hab' hbc' hca']
    show 𝒯.sign a'.1 b'.1 c'.1 = -𝒯.sign a.1 b.1 c.1
    have hga : Sum.map (g • ·) (g • ·) a'.1 = Sum.inr (𝒯.mate m) :=
      opposite_unique ha (by rw [hm]; exact ⟨he, rfl⟩)
    rw [← 𝒯.sign_smul g hab' hbc' hca', hga, hm]
    exact 𝒯.sign_mate (n := m) (hm ▸ hab) hbc (hm ▸ hca) (he ▸ hb) (he ▸ hc)
  rcases hA with h | h | h
  · exact first h ha hb hc hab hbc hca
  · rw [← tripleSign_rotate ((R x').wall a'), ← tripleSign_rotate ((R x).wall a)]
    exact first h hb hc ha hbc hca hab
  · rw [tripleSign_rotate ((R x').wall c') ((R x').wall a'),
      tripleSign_rotate ((R x).wall c) ((R x).wall a)]
    exact first h hc ha hb hca hab hbc

end Across

section Equiv

variable (hxy : 𝒯.T.Adj x y) (hxy' : 𝒯.T.Adj x' y') (hx : g • x' = y) (hy : g • y' = x)

/-- **The planes along the two sides of an edge correspond.** -/
def facesEquiv : classPlanes R x y ≃ classPlanes R x' y' where
  toFun a := ⟨(exists_across R hxy hx a.2).choose,
    ((exists_across R hxy hx a.2).choose_spec.symm hx hy).mem R hxy'⟩
  invFun b := ⟨(exists_across R hxy' (inv_smul_eq_iff.2 hy.symm) b.2).choose, by
    have h := (exists_across R hxy' (inv_smul_eq_iff.2 hy.symm) b.2).choose_spec.symm
      (inv_smul_eq_iff.2 hy.symm) (inv_smul_eq_iff.2 hx.symm)
    rw [inv_inv] at h
    exact h.mem R hxy⟩
  left_inv a := by
    have h := (exists_across R hxy hx a.2).choose_spec.symm hx hy
    exact Subtype.ext
      ((exists_across R hxy' (inv_smul_eq_iff.2 hy.symm) (h.mem R hxy')).choose_spec.right_unique h)
  right_inv b := by
    have h := (exists_across R hxy' (inv_smul_eq_iff.2 hy.symm) b.2).choose_spec.symm
      (inv_smul_eq_iff.2 hy.symm) (inv_smul_eq_iff.2 hx.symm)
    rw [inv_inv] at h
    exact Subtype.ext ((exists_across R hxy hx (h.mem R hxy)).choose_spec.right_unique h)

/-- A plane corresponds to the opposite one. -/
theorem across_facesEquiv (a : classPlanes R x y) :
    𝒯.Across y g a.1 (facesEquiv R hxy hxy' hx hy a).1 :=
  (exists_across R hxy hx a.2).choose_spec

/-- New faces correspond to new faces. -/
theorem facesEquiv_mem_edgeFaces_iff (a : classPlanes R x y) :
    (facesEquiv R hxy hxy' hx hy a).1 ∈ 𝒯.edgeFaces x' y' ↔ a.1 ∈ 𝒯.edgeFaces x y := by
  refine ⟨fun h => ?_, fun h => (across_facesEquiv R hxy hxy' hx hy a).mem_edgeFaces hx hy h⟩
  exact ((across_facesEquiv R hxy hxy' hx hy a).symm hx hy).mem_edgeFaces
    (inv_smul_eq_iff.2 hy.symm) (inv_smul_eq_iff.2 hx.symm) h

/-- The correspondence keeps orthogonality. -/
theorem inner_facesEquiv_eq_zero_iff (a b : classPlanes R x y) :
    ((R x').wall (facesEquiv R hxy hxy' hx hy a).1).inner
        ((R x').wall (facesEquiv R hxy hxy' hx hy b).1) = 0 ↔
      ((R x).wall a.1).inner ((R x).wall b.1) = 0 :=
  ((R x').inner_wall_eq_zero_iff _ _).trans <|
    ((across_facesEquiv R hxy hxy' hx hy a).adj_iff hx hy
      (across_facesEquiv R hxy hxy' hx hy b)).symm.trans ((R x).inner_wall_eq_zero_iff _ _).symm

/-- The correspondence moves with the symmetries of the edge. -/
theorem facesEquiv_smul {γ : MulAction.stabilizer G x} {γ' : MulAction.stabilizer G x'}
    (hγy : (γ : G) • y = y) (hγ : (γ' : G) = g⁻¹ * γ * g) (a b : classPlanes R x y)
    (hb : b.1 = γ • a.1) :
    (facesEquiv R hxy hxy' hx hy b).1 = γ' • (facesEquiv R hxy hxy' hx hy a).1 := by
  have h := across_facesEquiv R hxy hxy' hx hy b
  rw [hb] at h
  exact h.right_unique ((across_facesEquiv R hxy hxy' hx hy a).smul hγy hγ)

end Equiv

namespace Representatives

variable {I J : Type} (r : 𝒯.Representatives I J)

/-- The planes along a representative edge and along its partner. -/
def facesEquiv (j : J) :
    classPlanes R (r.vert (r.piece j)) (r.edge j).2 ≃
      classPlanes R (r.vert (r.piece (r.τ j))) (r.edge (r.τ j)).2 :=
  TreeOfPieces.facesEquiv R (r.adj_vert j) (r.adj_vert (r.τ j)) (r.move_smul_vert j)
    (r.move_smul_snd j)

/-- The reflection in a kept plane along an edge is carried to that in the corresponding one. -/
theorem edgeTransfer_refl_facesEquiv (hD : IsInvariant G D) (j : J) (h : r.edgeStab R j)
    (a : classPlanes R (r.vert (r.piece j)) (r.edge j).2) {k : K} (hk : a.1.1 = .inl k)
    (hh : ((R _).wall a.1).refl = (h : UpperHalfSpace ≃ᵢ UpperHalfSpace)) :
    (r.edgeTransfer hD R j h : UpperHalfSpace ≃ᵢ UpperHalfSpace) =
      ((R _).wall (r.facesEquiv R j a).1).refl := by
  have ha : 𝒯.Across (r.edge j).2 (r.move j) a.1 (r.facesEquiv R j a).1 :=
    across_facesEquiv R (r.adj_vert j) (r.adj_vert (r.τ j)) (r.move_smul_vert j)
      (r.move_smul_snd j) a
  rcases hb : (r.facesEquiv R j a).1.1 with k' | m <;>
    simp only [Across, hk, hb, Opposite, Sum.map_inl, Sum.map_inr] at ha
  have e₁ : 𝒯.keptFace _ ⟨k, ha.1⟩ = a.1 := Subtype.ext hk.symm
  have hk' : 𝒯.kv k' = r.vert (r.piece (r.τ j)) := by
    have := (r.facesEquiv R j a).1.2
    rwa [hb] at this
  have e₂ : 𝒯.keptFace _ ⟨k', hk'⟩ = (r.facesEquiv R j a).1 := Subtype.ext hb.symm
  rw [← e₂]
  refine r.edgeTransfer_refl hD R j h ⟨k, ha.1⟩ ⟨k', hk'⟩ (by rw [e₁]; exact hh) ?_
  rw [← ha.2.2, 𝒯.old_smul, inv_smul_smul]

/-- **The two bent surfaces of an edge are matched** by centres that are ideal exactly on faces
with infinitely many neighbours. -/
theorem isMatchedFrames (j : J)
    {C : 𝒯.Child (r.vert (r.piece j)) → Fin 4 → ℝ}
    {C' : 𝒯.Child (r.vert (r.piece (r.τ j))) → Fin 4 → ℝ}
    (hC : Pairing.IsFrame ((R _).walls.restrict (classPlanes R _ (r.edge j).2))
      (Subtype.val ⁻¹' 𝒯.edgeFaces _ (r.edge j).2) fun i => C i.1)
    (hC' : Pairing.IsFrame ((R _).walls.restrict (classPlanes R _ (r.edge (r.τ j)).2))
      (Subtype.val ⁻¹' 𝒯.edgeFaces _ (r.edge (r.τ j)).2) fun i => C' i.1)
    (hnull : ∀ a ∈ 𝒯.edgeFaces _ (r.edge j).2,
      lorentz (C a) (C a) = 0 ↔ ((𝒯.childGraph _).neighborSet a).Infinite)
    (hnull' : ∀ a ∈ 𝒯.edgeFaces _ (r.edge (r.τ j)).2,
      lorentz (C' a) (C' a) = 0 ↔ ((𝒯.childGraph _).neighborSet a).Infinite) :
    Pairing.IsMatchedFrames ((R _).walls.restrict (classPlanes R _ (r.edge j).2))
      (((R _).walls.restrict (classPlanes R _ (r.edge (r.τ j)).2)).comap (r.facesEquiv R j)
        (r.facesEquiv R j).injective)
      (Subtype.val ⁻¹' 𝒯.edgeFaces _ (r.edge j).2) (fun i => C i.1)
      (fun i => C' (r.facesEquiv R j i).1) := by
  have hxy := r.adj_vert j
  have hx := r.move_smul_vert j
  have hy := r.move_smul_snd j
  have hacr := fun a => across_facesEquiv R hxy (r.adj_vert (r.τ j)) hx hy a
  have hmem : ∀ a, (r.facesEquiv R j a).1 ∈ 𝒯.edgeFaces _ (r.edge (r.τ j)).2 ↔
      a.1 ∈ 𝒯.edgeFaces _ (r.edge j).2 := fun a =>
    facesEquiv_mem_edgeFaces_iff R hxy (r.adj_vert (r.τ j)) hx hy a
  refine ⟨hC, ?_, fun a b => (inner_facesEquiv_eq_zero_iff R hxy (r.adj_vert (r.τ j)) hx hy a
    b).symm, fun n hn a b ha hb => ?_, fun n hn => ?_⟩
  · have h := hC'.comap (r.facesEquiv R j)
    rwa [show (r.facesEquiv R j) ⁻¹' (Subtype.val ⁻¹' 𝒯.edgeFaces _ (r.edge (r.τ j)).2) =
      Subtype.val ⁻¹' 𝒯.edgeFaces _ (r.edge j).2 from Set.ext hmem] at h
  · have hna := ((R _).inner_wall_eq_zero_iff n.1 a.1).1 ha
    have hnb := ((R _).inner_wall_eq_zero_iff n.1 b.1).1 hb
    refine ⟨(hacr n).inner_eq_neg_one R hxy hx hy hn (hacr a) (hacr b) hna hnb, fun h => ?_⟩
    exact ((hacr n).symm hx hy).inner_eq_neg_one R (r.adj_vert (r.τ j))
      (inv_smul_eq_iff.2 hy.symm) (inv_smul_eq_iff.2 hx.symm) ((hmem n).2 hn)
      ((hacr a).symm hx hy) ((hacr b).symm hx hy) (((hacr n).adj_iff hx hy (hacr a)).1 hna)
      (((hacr n).adj_iff hx hy (hacr b)).1 hnb) h
  · rw [hnull _ hn, hnull' _ ((hmem n).2 hn)]
    exact (hacr n).infinite_neighborSet_iff R hxy hx hy hn

end Representatives

end TreeOfPieces

end Manifold3.Pattern

end
