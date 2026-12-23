/-
The boundary conditions on cylinders and collars exist and are unique.
-/
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Corners
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Gluing
import Canon.Lemmas.StatementNotions.PLProducts.Intervals

/-!
# Existence and uniqueness of boundary conditions

The boundary of a cylinder, and of a manifold with a collar, is covered by two pieces and a side,
which meet in copies of `∂Y`.  Hence fields on the two pieces that restrict to `d` on `∂Y` have
exactly one common boundary condition with the product field of `d` on the side.

## Main results

* `PLBlob.Manifold.isProduct_cylinderProj`: the projection of a cylinder is that of a product.
* `PLBlob.SystemOfFields.existsUnique_cylinder`, `PLBlob.SystemOfFields.existsUnique_collar_right`,
  `PLBlob.SystemOfFields.existsUnique_collar_left`: existence and uniqueness.
-/

open Set PLTopology Topology

noncomputable section

namespace PLBlob

/-- The product of a set with an interval, moved to an interval that starts at `0`. -/
theorem exists_prodSet_homeo {N : ℕ} (P : Set (Fin N → ℝ)) (s t : ℝ) :
    ∃ e : PLHomeo (prodSet (Icc s t) P) {p : (Fin N → ℝ) × ℝ | ∃ _ : p.1 ∈ P, p.2 ∈ Icc 0 (t - s)},
      ∀ q, (e q).1.1 = Fin.tail q.1 := by
  let Q : Set ((Fin N → ℝ) × ℝ) := {p | ∃ _ : p.1 ∈ P, p.2 ∈ Icc 0 (t - s)}
  let f (q : prodSet (Icc s t) P) : Q :=
    ⟨(Fin.tail q.1, q.1 0 - s), q.2.2, sub_nonneg.2 q.2.1.1, sub_le_sub_right q.2.1.2 _⟩
  let g (p : Q) : prodSet (Icc s t) P := ⟨Fin.cons (p.1.2 + s) p.1.1,
    ⟨le_add_of_nonneg_left p.2.2.1, add_le_of_le_sub_right p.2.2.2⟩, p.2.1⟩
  have hf : IsPL f := (isPL_iff_isPLOn (f' := fun q : Fin (N + 1) → ℝ => (Fin.tail q, q 0 - s))
    fun _ => rfl).2 fun _ _ => ⟨univ, Filter.univ_mem, IsPLOn.prodMk
      (isPLOn_pi (f := fun q : Fin (N + 1) → ℝ => Fin.tail q) fun i => isPLOn_apply i.succ univ)
      ((isPLOn_apply 0 univ).sub (isPLOn_const s univ))⟩
  have hg : IsPL g := (isPL_iff_isPLOn
    (f' := fun p : (Fin N → ℝ) × ℝ => (Fin.cons (p.2 + s) p.1 : Fin (N + 1) → ℝ)) fun _ => rfl).2
      fun _ _ => ⟨univ, Filter.univ_mem, isPLOn_pi <| Fin.cases
        ((isPLOn_of_isLinearMap (LinearMap.snd ℝ (Fin N → ℝ) ℝ).isLinear univ).add
          (isPLOn_const s univ)) fun i => isPLOn_of_isLinearMap
            ((LinearMap.proj (φ := fun _ : Fin N => ℝ) i).comp (.fst ℝ _ ℝ)).isLinear univ⟩
  have hgf (q) : g (f q) = q := Subtype.ext <| (congrArg (fun r =>
    (Fin.cons r (Fin.tail q.1) : Fin (N + 1) → ℝ)) (sub_add_cancel (q.1 0) s)).trans
      (Fin.cons_self_tail q.1)
  have hfg (p) : f (g p) = p := Subtype.ext (Prod.ext rfl (add_sub_cancel_right _ _))
  exact ⟨⟨⟨⟨f, g, hgf, hfg⟩, hf.continuous, hg.continuous⟩, hf, hg⟩, fun _ => rfl⟩

/-- The projection of a cylinder is that of a product with an interval. -/
theorem Manifold.isProduct_cylinderProj {k : ℕ} (Y : Manifold k) (J : OneBall) :
    IsIntervalProduct ∅ (Y.cylinderProj J) :=
  let ⟨e, he⟩ := exists_prodSet_homeo Y.carrier J.1.fst J.1.snd
  ⟨_, isPL_const (⟨J.1.snd - J.1.fst, trivial⟩ : (univ : Set ℝ)), fun _ h => h.elim,
    fun _ _ => sub_pos.2 J.2, e, he⟩

namespace SystemOfFields

variable {n k l : ℕ} {S : SystemOfFields n} {X : Manifold (k + 1)} {B Y : Manifold k} {J : OneBall}
  {β : B → X} {τ : Y → X} {σ : Y.bdry.cylinder J → X}

theorem RestrictsBd.exists_common {Z : Manifold l} {f : Z → X} {c c' : S.Field X.boundary}
    {z : S.Field Z} (h : S.RestrictsBd f c z) (h' : S.RestrictsBd f c' z) :
    ∃ g : Z → X.boundary, X.incl ∘ g = f ∧ S.Restricts g c z ∧ S.Restricts g c' z := by
  obtain ⟨g, rfl, hg⟩ := h
  obtain ⟨g', h, hg'⟩ := h'
  exact ⟨g, rfl, hg, (X.incl_injective.comp_left h : g' = g) ▸ hg'⟩

/-- There is at most one boundary condition. -/
theorem subsingleton_boundaryConditions
    (h : ∀ q ∈ range X.incl, q ∈ range β ∨ q ∈ range τ ∨ q ∈ range σ) (b : S.Field B)
    (a : S.Field Y) (d : S.Field Y.bdry) : (S.boundaryConditions J β τ σ b a d).Subsingleton := by
  rintro c ⟨hβ, hτ, z, hz, hσ⟩ c' ⟨hβ', hτ', z', hz', hσ'⟩
  obtain rfl := S.restricts_unique hz hz'
  obtain ⟨β', rfl, hcβ, hcβ'⟩ := hβ.exists_common hβ'
  obtain ⟨τ', rfl, hcτ, hcτ'⟩ := hτ.exists_common hτ'
  obtain ⟨σ', rfl, hcσ, hcσ'⟩ := hσ.exists_common hσ'
  have hcover (w : X.boundary) : w ∈ range β' ∨ w ∈ range τ' ∨ w ∈ range σ' :=
    (h _ ⟨w, rfl⟩).imp (fun ⟨x, hx⟩ => ⟨x, X.incl_injective hx⟩)
      (.imp (fun ⟨x, hx⟩ => ⟨x, X.incl_injective hx⟩) fun ⟨x, hx⟩ => ⟨x, X.incl_injective hx⟩)
  cases k with
  | zero =>
    refine eq_of_restricts₂ (fun w => (hcover w).imp id (Or.resolve_right · ?_)) hcβ hcτ hcβ' hcτ'
    rintro ⟨q, -⟩
    exact q.2.2.elim fun _ h => h.1
  | succ k => exact eq_of_restricts₃ hcover hcβ hcτ hcσ hcβ' hcτ' hcσ'

/-- The map `s` is one of the ends of the cylinder. -/
def IsEnd (s : Y → Y.cylinder J) : Prop := s = Y.cylinderStart J ∨ s = Y.cylinderEnd J

theorem IsEnd.isPL {s : Y → Y.cylinder J} : IsEnd s → IsPL s := by
  rintro (rfl | rfl)
  exacts [Y.isPL_cylinderStart J, Y.isPL_cylinderEnd J]

theorem IsEnd.proj {s : Y → Y.cylinder J} : IsEnd s → ∀ y, Y.cylinderProj J (s y) = y := by
  rintro (rfl | rfl) <;> exact fun _ => rfl

theorem IsEnd.mem {s : Y → Y.cylinder J} : IsEnd s → ∀ y, s y ∈ range (Y.cylinder J).incl := by
  rintro (rfl | rfl) y
  exacts [Y.mem_range_cylinder_incl.2 (.inl ⟨y, rfl⟩),
    Y.mem_range_cylinder_incl.2 (.inr (.inl ⟨y, rfl⟩))]

/-- The boundary of `X` consists of the images of `β` and `τ`, which are disjoint, and of the side
`σ`, whose ends `s` and `s'` are its intersections with them. -/
structure IsBoundaryCover (β : B → X) (τ : Y → X) (σ : Y.bdry.cylinder J → X) (ι : Y.bdry → B)
    (s s' : Y.bdry → Y.bdry.cylinder J) : Prop where
  isPL_left : IsPL β
  isPL_right : IsPL τ
  isPL_side : IsPL σ
  injective_left : Function.Injective β
  injective_right : Function.Injective τ
  injective_side : Function.Injective σ
  mem_iff : ∀ q, q ∈ range X.incl ↔ q ∈ range β ∨ q ∈ range τ ∨ q ∈ range σ
  left_ne_right : ∀ x y, β x ≠ τ y
  isPL_corner : IsPL ι
  corner_mem : ∀ y, ι y ∈ B.rim
  isEnd_fst : IsEnd s
  isEnd_snd : IsEnd s'
  left_eq_side_iff : ∀ x q, β x = σ q ↔ ∃ y, x = ι y ∧ q = s y
  right_eq_side_iff : ∀ x q, τ x = σ q ↔ ∃ y, x = Y.bdryIncl y ∧ q = s' y

/-- Boundary conditions exist. -/
theorem IsBoundaryCover.exists_mem {ι : Y.bdry → B} {s s' : Y.bdry → Y.bdry.cylinder J}
    (h : IsBoundaryCover β τ σ ι s s') {b : S.Field B} {a : S.Field Y} {d : S.Field Y.bdry}
    (hb : S.Restricts ι b d) (ha : S.Restricts Y.bdryIncl a d) (hk : k - 1 < n) :
    (S.boundaryConditions J β τ σ b a d).Nonempty := by
  obtain ⟨β', hβ', rfl⟩ := exists_incl_comp_eq h.isPL_left fun x => (h.mem_iff _).2 (.inl ⟨x, rfl⟩)
  obtain ⟨τ', hτ', rfl⟩ := exists_incl_comp_eq h.isPL_right fun x =>
    (h.mem_iff _).2 (.inr (.inl ⟨x, rfl⟩))
  obtain ⟨σ', hσ', rfl⟩ := exists_incl_comp_eq h.isPL_side fun x =>
    (h.mem_iff _).2 (.inr (.inr ⟨x, rfl⟩))
  obtain ⟨z, hz⟩ := S.exists_restricts_product hk (.inl (Y.bdry.isProduct_cylinderProj J)) d
  suffices ∃ c, S.Restricts β' c b ∧ S.Restricts τ' c a ∧ S.Restricts σ' c z by
    obtain ⟨c, hcb, hca, hcz⟩ := this
    exact ⟨c, ⟨β', rfl, hcb⟩, ⟨τ', rfl, hca⟩, z, hz, σ', rfl, hcz⟩
  have hcover (w : X.boundary) : w ∈ range β' ∨ w ∈ range τ' ∨ w ∈ range σ' :=
    ((h.mem_iff _).1 ⟨w, rfl⟩).imp (fun ⟨x, hx⟩ => ⟨x, X.incl_injective hx⟩)
      (.imp (fun ⟨x, hx⟩ => ⟨x, X.incl_injective hx⟩) fun ⟨x, hx⟩ => ⟨x, X.incl_injective hx⟩)
  have hne (x y) : β' x ≠ τ' y := fun hxy => h.left_ne_right x y (congrArg X.incl hxy)
  have hβi := h.injective_left.of_comp
  have hτi := h.injective_right.of_comp
  cases k with
  | zero =>
    have hE : IsEmpty Y.bdry := ⟨fun y => y.2.elim fun _ h => h.1⟩
    have hE' : IsEmpty (Y.bdry.cylinder J) := ⟨fun q => hE.false (Y.bdry.cylinderProj J q)⟩
    have hsum : Manifold.IsSum β' τ' := ⟨hβ', hτ', hβi, hτi, disjoint_left.2 (by
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      exact hne x y hy.symm), codisjoint_iff.2 (eq_univ_of_forall fun w =>
        (hcover w).imp id (Or.resolve_right · fun ⟨q, _⟩ => hE'.false q))⟩
    obtain ⟨c, hcb, hca⟩ := S.exists_sum hsum b a
    have := S.restricts_comp (restricts_of_isEmpty (isEmptyElim : Y.bdry → X.boundary) c d) hz
    exact ⟨c, hcb, hca, (funext isEmptyElim : _ = σ') ▸ this⟩
  | succ k =>
    have hzd {s : Y.bdry → Y.bdry.cylinder J} (hs : IsEnd s) : S.Restricts s z d :=
      S.restricts_of_comp hs.isPL hz
        ((funext hs.proj : Y.bdry.cylinderProj J ∘ s = id) ▸ S.restricts_id d)
    exact exists_restricts_of_seams hβ' hτ' hσ' hβi hτi h.injective_side.of_comp h.isPL_corner
      Y.isPL_bdryIncl h.isEnd_fst.isPL h.isEnd_snd.isPL
      (Function.LeftInverse.injective h.isEnd_fst.proj)
      (Function.LeftInverse.injective h.isEnd_snd.proj) h.corner_mem Y.bdryIncl_mem_rim
      h.isEnd_fst.mem h.isEnd_snd.mem hcover hne
      (fun x q => X.incl_injective.eq_iff.symm.trans (h.left_eq_side_iff x q))
      (fun x q => X.incl_injective.eq_iff.symm.trans (h.right_eq_side_iff x q)) hb ha
      (hzd h.isEnd_fst) (hzd h.isEnd_snd)

theorem isBoundaryCover_cylinder (Y : Manifold k) (J : OneBall) :
    IsBoundaryCover (Y.cylinderStart J) (Y.cylinderEnd J) (Y.cylinderSide J) Y.bdryIncl
      (Y.bdry.cylinderStart J) (Y.bdry.cylinderEnd J) where
  isPL_left := Y.isPL_cylinderStart J
  isPL_right := Y.isPL_cylinderEnd J
  isPL_side := isPL_inclusion (P := (Y.bdry.cylinder J).carrier) (Q := (Y.cylinder J).carrier)
    fun _ hq => ⟨hq.1, Subtype.coe_image_subset _ _ hq.2⟩
  injective_left := Y.cylinderStart_injective J
  injective_right := Y.cylinderEnd_injective J
  injective_side q r h := Subtype.ext (congrArg (fun z : Y.cylinder J => z.1) h)
  mem_iff _ := Y.mem_range_cylinder_incl
  left_ne_right x y h := J.2.ne (congrArg (fun q => (Y.cylinderHeight J q).1) h)
  isPL_corner := Y.isPL_bdryIncl
  corner_mem := Y.bdryIncl_mem_rim
  isEnd_fst := .inl rfl
  isEnd_snd := .inr rfl
  left_eq_side_iff x q := by
    constructor
    · exact fun h => ⟨Y.bdry.cylinderProj J q, congrArg (Y.cylinderProj J) h,
        Manifold.cylinder_ext (congrArg (Y.cylinderHeight J) h).symm rfl⟩
    · rintro ⟨y, rfl, rfl⟩
      rfl
  right_eq_side_iff x q := by
    constructor
    · exact fun h => ⟨Y.bdry.cylinderProj J q, congrArg (Y.cylinderProj J) h,
        Manifold.cylinder_ext (congrArg (Y.cylinderHeight J) h).symm rfl⟩
    · rintro ⟨y, rfl, rfl⟩
      rfl

/-- **Boundary conditions on a cylinder** exist and are unique. -/
theorem existsUnique_cylinder {b a : S.Field Y} {d : S.Field Y.bdry}
    (hb : S.Restricts Y.bdryIncl b d) (ha : S.Restricts Y.bdryIncl a d) (hk : k - 1 < n) :
    ∃! c, c ∈ S.boundaryConditions J (Y.cylinderStart J) (Y.cylinderEnd J) (Y.cylinderSide J)
      b a d := by
  have h := isBoundaryCover_cylinder Y J
  obtain ⟨c, hc⟩ := h.exists_mem hb ha hk
  exact ⟨c, hc, fun c' hc' =>
    subsingleton_boundaryConditions (fun q => (h.mem_iff q).1) b a d hc' hc⟩

section Collar

variable {M : Manifold (k + 1)} (p : BoundaryPart M Y)

theorem isBoundaryCover_collar {m : ℝ} {hm : m = J.1.fst ∨ m = J.1.snd} {ι : Y.bdry → p.rest}
    (hι : ∀ y, p.restIncl (ι y) = p.incl (Y.bdryIncl y)) {e : Y → Y.cylinder J}
    {s s' : Y.bdry → Y.bdry.cylinder J} (he : IsEnd e) (hs : IsEnd s) (hs' : IsEnd s')
    (hsm : ∀ y, (Y.bdry.cylinderHeight J (s y)).1 = m)
    (hem : ∀ y, (Y.cylinderHeight J (e y)).1 ≠ m)
    (hes : ∀ y q, e y = Y.cylinderSide J q ↔ ∃ z, y = Y.bdryIncl z ∧ q = s' z)
    (hmem : ∀ q, q ∈ range (p.collar J m hm).incl ↔ q ∈ range (p.collarRest J hm) ∨
      q ∈ range (p.collarCylinder J hm ∘ e) ∨
        q ∈ range (p.collarCylinder J hm ∘ Y.cylinderSide J)) :
    IsBoundaryCover (p.collarRest J hm) (p.collarCylinder J hm ∘ e)
      (p.collarCylinder J hm ∘ Y.cylinderSide J) ι s s' := by
  obtain ⟨ι', hι', hιr, hιp⟩ := p.exists_corner
  obtain rfl : ι' = ι := funext fun y =>
    p.restIncl_injective (((hιp _ _).2 ⟨y, rfl, rfl⟩).trans (hι y).symm)
  have hC := isBoundaryCover_cylinder Y J
  have hi := p.collarCylinder_injective J hm
  exact ⟨p.isPL_collarRest J hm, (p.isPL_collarCylinder J hm).comp he.isPL,
    (p.isPL_collarCylinder J hm).comp hC.isPL_side, p.collarRest_injective J hm,
    hi.comp (Function.LeftInverse.injective he.proj), hi.comp hC.injective_side, hmem,
    fun x y h => hem y (congrArg (fun q => (p.collarHeight q).1) h).symm, hι', hιr, hs, hs',
    p.collarRest_eq_iff hιp hs.proj hsm, fun x q => hi.eq_iff.trans (hes x q)⟩

variable {r : S.Field p.rest} {a : S.Field Y} {d : S.Field Y.bdry} {ι : Y.bdry → p.rest}

/-- **Boundary conditions on a manifold with a collar** at its right exist and are unique. -/
theorem existsUnique_collar_right (hι : ∀ y, p.restIncl (ι y) = p.incl (Y.bdryIncl y))
    (hr : S.Restricts ι r d) (ha : S.Restricts Y.bdryIncl a d) (hk : k - 1 < n) :
    ∃! c, c ∈ S.boundaryConditions J (p.collarRest J (.inl rfl))
      (p.collarCylinder J (.inl rfl) ∘ Y.cylinderEnd J)
      (p.collarCylinder J (.inl rfl) ∘ Y.cylinderSide J) r a d := by
  have h := isBoundaryCover_collar p hι (e := Y.cylinderEnd J) (.inr rfl) (.inl rfl) (.inr rfl)
    (fun _ => rfl) (fun _ => J.2.ne') (isBoundaryCover_cylinder Y J).right_eq_side_iff
    fun _ => p.mem_range_collar_right_incl
  obtain ⟨c, hc⟩ := h.exists_mem hr ha hk
  exact ⟨c, hc, fun c' hc' =>
    subsingleton_boundaryConditions (fun q => (h.mem_iff q).1) r a d hc' hc⟩

/-- **Boundary conditions on a manifold with a collar** at its left exist and are unique. -/
theorem existsUnique_collar_left (hι : ∀ y, p.restIncl (ι y) = p.incl (Y.bdryIncl y))
    (hr : S.Restricts ι r d) (ha : S.Restricts Y.bdryIncl a d) (hk : k - 1 < n) :
    ∃! c, c ∈ S.boundaryConditions J (p.collarRest J (.inr rfl))
      (p.collarCylinder J (.inr rfl) ∘ Y.cylinderStart J)
      (p.collarCylinder J (.inr rfl) ∘ Y.cylinderSide J) r a d := by
  have h := isBoundaryCover_collar p hι (e := Y.cylinderStart J) (.inl rfl) (.inr rfl) (.inl rfl)
    (fun _ => rfl) (fun _ => J.2.ne) (isBoundaryCover_cylinder Y J).left_eq_side_iff
    fun _ => p.mem_range_collar_left_incl
  obtain ⟨c, hc⟩ := h.exists_mem hr ha hk
  exact ⟨c, hc, fun c' hc' =>
    subsingleton_boundaryConditions (fun q => (h.mem_iff q).1) r a d hc' hc⟩

end Collar

end SystemOfFields

end PLBlob

end
