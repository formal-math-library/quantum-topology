/-
A left inverse of the map of the mirror group into the group of the flipped double.
-/
import Canon.Lemmas.FundamentalGroup.CocycleHom
import Canon.Lemmas.FundamentalGroup.CocyclePatch
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.Twist

/-!
# Undoing the flip

Adapted path classes give each copy of a double a cocycle with values in the mirror group: the
values of the folded paths, conjugated in the second copy by the mirrors of the chosen points.
They agree in the collar, so van Kampen gives a homomorphism on the group of the double, and the
map into the flipped double takes it back to the group.

## Main definitions

* `LowDimensionalTopology.Doubling.IsFlipCut.SeamPaths.reflection`: the mirrors conjugated by the loop.
* `LowDimensionalTopology.Doubling.sheet`: a copy with the collar.

## Main results

* `LowDimensionalTopology.Doubling.IsFlipCut.SeamPaths.exists_gluedValue`: the glued cocycle.
* `LowDimensionalTopology.Doubling.IsFlipCut.exists_unflip`: the left inverse.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Doubling

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M] {D : Doubling X M} {a₀ : D.seam}
  {C : Canon.TwoSidedCut M} {hC : D.IsFlipCut a₀ C} {ι : Type*} {a : ι → D.seam}
  {γ : ∀ j, Path (a j : X) (a₀ : X)}

variable (D C) in
/-- A copy with the collar: what is off the other copy, and the collar. -/
def sheet (b : Bool) : Set M :=
  (range (D.copy (!b)))ᶜ ∪ range C.collar

/-- A sheet is open. -/
theorem isOpen_sheet [T2Space M] (b : Bool) : IsOpen (D.sheet C b) :=
  (D.isClosed_range_copy _).isOpen_compl.union C.isOpenEmbedding.isOpen_range

include hC in
/-- A point of both copies lies in the collar. -/
theorem IsFlipCut.mem_range_collar {z : M} (h₀ : z ∈ range (D.copy false))
    (h₁ : z ∈ range (D.copy true)) : z ∈ range C.collar := by
  rw [D.range_copy] at h₀ h₁
  exact C.surface_subset_range (hC.surface_eq ▸
    ⟨D.fold z, (D.copy_eq_iff _).1 (h₀.trans h₁.symm), h₀⟩)

include hC in
/-- A copy lies in its sheet. -/
theorem IsFlipCut.copy_mem_sheet (b : Bool) (x : X) : D.copy b x ∈ D.sheet C b := by
  by_cases h : D.copy b x ∈ range (D.copy (!b))
  · cases b
    exacts [.inr (hC.mem_range_collar (mem_range_self x) h),
      .inr (hC.mem_range_collar h (mem_range_self x))]
  · exact .inl h

/-- The two sheets cover. -/
theorem IsFlipCut.mem_sheet_union (hC : D.IsFlipCut a₀ C) (z : M) :
    z ∈ D.sheet C false ∪ D.sheet C true := by
  obtain ⟨b, x, rfl⟩ := D.exists_copy z
  cases b
  exacts [.inl (hC.copy_mem_sheet _ x), .inr (hC.copy_mem_sheet _ x)]

namespace IsFlipCut.SeamPaths

variable (P : hC.SeamPaths a γ)

/-- A mirror conjugated by the loop. -/
def reflection (j : ι) : MirrorGroup (D.seamGroups a γ) :=
  MirrorGroup.incl _ (FundamentalGroup.fromPath P.conj)⁻¹ * MirrorGroup.mirror _ j *
    MirrorGroup.incl _ (FundamentalGroup.fromPath P.conj)

/-- It is an involution. -/
theorem reflection_mul_self (j : ι) : P.reflection j * P.reflection j = 1 := by
  rw [reflection, map_inv]
  simp [mul_assoc, ← mul_assoc (MirrorGroup.mirror _ j) (MirrorGroup.mirror _ j)]

/-- It is its inverse. -/
theorem inv_reflection (j : ι) : (P.reflection j)⁻¹ = P.reflection j :=
  inv_eq_of_mul_eq_one_right (P.reflection_mul_self j)

/-- The value of the fold of a path. -/
def foldValue (y z : M) (p : Path y z) : MirrorGroup (D.seamGroups a γ) :=
  MirrorGroup.incl _ (conjValue P.path _ _ (p.map D.fold.continuous))

/-- The value in the second copy. -/
def reflectedValue (y z : M) (p : Path y z) : MirrorGroup (D.seamGroups a γ) :=
  P.reflection (P.index (D.fold y)) * P.foldValue y z p * P.reflection (P.index (D.fold z))

/-- In the collar the chosen point is constant and its mirror commutes with the values. -/
theorem foldValue_collar (ha : ∀ s : D.seam, ∃ j, Joined (a j) s) {s s' : C.surface} {u u' : ℝ}
    (Γ : Path (s, u) (s', u')) :
    P.index (D.fold (C.collar (s', u'))) = P.index (D.fold (C.collar (s, u))) ∧
      P.reflectedValue _ _ (Γ.map C.isOpenEmbedding.continuous) =
        P.foldValue _ _ (Γ.map C.isOpenEmbedding.continuous) := by
  obtain ⟨j, hj⟩ := ha (hC.seamMap s)
  obtain ⟨hi, d, hd⟩ := P.path_fold s u j hj
  obtain ⟨hi', d', hd'⟩ := P.path_fold s' u' j
    (hj.trans ⟨(Γ.map continuous_fst).map hC.seamMap.continuous⟩)
  refine ⟨hi'.trans hi.symm, ?_⟩
  set k := FundamentalGroup.fromPath P.conj with hk
  obtain ⟨h, hh, he⟩ : ∃ h ∈ D.seamGroups a γ j,
      (conjValue P.path _ _ ((Γ.map C.isOpenEmbedding.continuous).map D.fold.continuous))⁻¹ =
        k⁻¹ * h * k := by
    refine ⟨_, (FundamentalGroup.mem_peripheralSubgroup_iff_exists_loop _ _ _ _).2
      ⟨d.trans (((Γ.map continuous_fst).map hC.seamMap.continuous).trans d'.symm), rfl⟩, ?_⟩
    rw [hC.conjValue_fold_collar P.path _ _ hd hd' Γ, inv_inv]
    show _ = FundamentalGroup.fromPath
      (P.conj.trans (Path.Homotopic.Quotient.trans _ P.conj.symm))
    simp only [Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Canon.quotient_trans_symm, Canon.quotient_symm_symm,
      Path.Homotopic.Quotient.trans_assoc]
  show P.reflection _ * MirrorGroup.incl _ (conjValue P.path _ _ _) * P.reflection _ =
    MirrorGroup.incl _ (conjValue P.path _ _ _)
  rw [hi, hi', inv_eq_iff_eq_inv.1 he, mul_inv_rev, mul_inv_rev, inv_inv, map_mul, map_mul,
    map_inv, map_inv, reflection, ← hk, map_inv]
  have hc := ((MirrorGroup.commute_mirror (D.seamGroups a γ) hh).inv_left).eq
  calc _ = (MirrorGroup.incl _ k)⁻¹ * (MirrorGroup.mirror _ j * (MirrorGroup.incl _ h)⁻¹) *
        MirrorGroup.mirror _ j * MirrorGroup.incl _ k := by group
    _ = _ := by
      rw [← hc, mul_assoc _ _ (MirrorGroup.mirror _ j), mul_assoc (MirrorGroup.incl _ h)⁻¹,
        MirrorGroup.mirror_mul_self, mul_one]
      group

/-- A path in the collar in coordinates. -/
theorem exists_coord {y z : M} (p : Path y z) (hp : ∀ t, p t ∈ range C.collar) :
    ∃ (s s' : C.surface) (u u' : ℝ) (Γ : Path (s, u) (s', u')) (hy : y = C.collar (s, u))
      (hz : z = C.collar (s', u')), p = (Γ.map C.isOpenEmbedding.continuous).cast hy hz :=
  ⟨_, _, _, _, (p.subtypeMk hp).map C.continuous_coord,
    (C.collar_coord ⟨y, p.source ▸ hp 0⟩).symm, (C.collar_coord ⟨z, p.target ▸ hp 1⟩).symm,
    Path.ext (funext fun t => (C.collar_coord ⟨p t, hp t⟩).symm)⟩

variable [T2Space M]

/-- **The two values glue to one cocycle.** -/
theorem exists_gluedValue (ha : ∀ s : D.seam, ∃ j, Joined (a j) s) :
    ∃ Ψ : ∀ y z : M, Path y z → MirrorGroup (D.seamGroups a γ), VanKampen.IsCocycleOn univ Ψ ∧
      (∀ {y z : M} (p : Path y z), (∀ t, p t ∈ D.sheet C false) →
        Ψ _ _ p = P.foldValue _ _ p) ∧
      ∀ {y z : M} (p : Path y z), (∀ t, p t ∈ D.sheet C true) →
        Ψ _ _ p = P.reflectedValue _ _ p := by
  have hΦ : ∀ s, VanKampen.IsCocycleOn s P.foldValue := fun s =>
    (IsCocycleOn.map_hom ((isCocycleOn_conjValue P.path univ).comap D.fold.continuous) _).mono
      (fun _ _ => trivial)
  have hΦ' : ∀ s, VanKampen.IsCocycleOn s P.reflectedValue := fun s =>
    ((hΦ s).gauge fun z => P.reflection (P.index (D.fold z))).congr fun p _ => by
      simp [reflectedValue, inv_reflection]
  obtain ⟨Ψ, hΨ, hΨ₀, hΨ₁⟩ := VanKampen.exists_isCocycleOn_union_of_eq (isOpen_sheet false)
    (isOpen_sheet true) (hΦ _) (hΦ' _) fun {y z} p hp₀ hp₁ => by
      have hpV : ∀ t, p t ∈ range C.collar := fun t => by
        rcases hp₀ t with h₀ | h₀
        · rcases hp₁ t with h₁ | h₁
          · obtain ⟨b, x, hx⟩ := D.exists_copy (p t)
            cases b
            exacts [absurd ⟨x, hx⟩ h₁, absurd ⟨x, hx⟩ h₀]
          · exact h₁
        · exact h₀
      obtain ⟨s, s', u, u', Γ, rfl, rfl, rfl⟩ := exists_coord p hpV
      rw [Path.cast_rfl_rfl]
      exact (P.foldValue_collar ha Γ).2.symm
  exact ⟨Ψ, hΨ.mono fun z _ => hC.mem_sheet_union z, hΨ₀, hΨ₁⟩

variable {Ψ : ∀ y z : M, Path y z → MirrorGroup (D.seamGroups a γ)}

omit [T2Space M] in
/-- The glued value of a path in the first copy. -/
theorem glued_copy_false
    (h₀ : ∀ {y z : M} (p : Path y z), (∀ t, p t ∈ D.sheet C false) →
      Ψ _ _ p = P.foldValue _ _ p) {x x' : X} (l : Path x x') :
    Ψ _ _ (l.map (D.copy false).continuous) = MirrorGroup.incl _ (conjValue P.path _ _ l) := by
  rw [h₀ _ fun t => hC.copy_mem_sheet false (l t)]
  exact congrArg (MirrorGroup.incl _) (VanKampen.congr_of_forall_eq (conjValue P.path)
    ((l.map (D.copy false).continuous).map D.fold.continuous) l fun t => D.fold_copy false (l t))

omit [T2Space M] in
/-- The glued value of a path in the second copy. -/
theorem glued_copy_true
    (h₁ : ∀ {y z : M} (p : Path y z), (∀ t, p t ∈ D.sheet C true) →
      Ψ _ _ p = P.reflectedValue _ _ p) {x x' : X} (l : Path x x') {y z : M} (p : Path y z)
    (hp : ∀ t, p t = D.copy true (l t)) :
    Ψ _ _ p = P.reflection (P.index x) * MirrorGroup.incl _ (conjValue P.path _ _ l) *
      P.reflection (P.index x') := by
  rw [h₁ _ fun t => hp t ▸ hC.copy_mem_sheet true (l t), reflectedValue]
  have hx : D.fold y = x := by rw [← p.source, hp, D.fold_copy, l.source]
  have hx' : D.fold z = x' := by rw [← p.target, hp, D.fold_copy, l.target]
  have he := congrArg (MirrorGroup.incl (D.seamGroups a γ))
    (VanKampen.congr_of_forall_eq (conjValue P.path) (p.map D.fold.continuous) l fun t =>
      show D.fold (p t) = l t by rw [hp, D.fold_copy])
  rw [foldValue, he, hx, hx']

omit [T2Space M] in
/-- The class to a point of the seam. -/
theorem exists_path_seam (e : D.seam) {j : ι} (hj : Joined (a j) e) :
    P.index e = j ∧ ∃ d : Path (a j) e,
      P.path e = P.conj.trans ((qmk (γ j)).symm.trans (qmk (d.map continuous_subtype_val))) := by
  obtain ⟨s, rfl⟩ : ∃ s, hC.seamMap s = e :=
    ⟨⟨D.copy false e, hC.surface_eq ▸ mem_image_of_mem _ e.2⟩, Subtype.ext (D.fold_copy false _)⟩
  obtain ⟨hi, d, hd⟩ := P.path_fold s 0 j hj
  have hfold : (hC.seamMap s : X) = D.fold (C.collar (s, 0)) := by
    rw [C.collar_zero]
    rfl
  refine ⟨hfold ▸ hi, d, ?_⟩
  have hmove : ∀ x (hx : x = D.fold (C.collar (s, 0))),
      P.path x = (P.path (D.fold (C.collar (s, 0)))).cast rfl hx := by
    rintro x rfl
    exact (Path.Homotopic.Quotient.cast_rfl_rfl _).symm
  rw [hmove _ hfold, hd, trans_cast rfl rfl hfold, Path.Homotopic.Quotient.cast_rfl_rfl,
    ← Path.Homotopic.Quotient.mk_cast,
    show (hC.foldPath s 0).cast rfl hfold = Path.refl _ from Path.ext (funext fun t => by
      show D.fold (C.collar (s, AffineMap.lineMap (0 : ℝ) 0 (t : ℝ))) = (hC.seamMap s : X)
      rw [hfold]
      simp),
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]

/-- The map into the flipped double takes the glued value of a loop back to its class. -/
theorem flipMap_glued (ha : ∀ s : D.seam, ∃ j, Joined (a j) s)
    (hΨ : VanKampen.IsCocycleOn univ Ψ)
    (h₀ : ∀ {y z : M} (p : Path y z), (∀ t, p t ∈ D.sheet C false) →
      Ψ _ _ p = P.foldValue _ _ p)
    (h₁ : ∀ {y z : M} (p : Path y z), (∀ t, p t ∈ D.sheet C true) →
      Ψ _ _ p = P.reflectedValue _ _ p) (l : Path (D.base a₀) (D.base a₀)) :
    D.flipMap a γ (Ψ _ _ l) = (SemidirectProduct.inl (FundamentalGroup.fromPath (qmk l)))⁻¹ := by
  let W := D.liftPotential P.path
  let T : ∀ y z : M, Path y z → D.FlipGroup a₀ := fun y z p =>
    SemidirectProduct.inl (conjValue W y z p)
  let ν : M → D.FlipGroup a₀ := fun z =>
    bif D.side z then D.flipMap a γ (P.reflection (P.index (D.fold z))) * D.flipElem a₀ else 1
  let T' : ∀ y z : M, Path y z → D.FlipGroup a₀ := fun y z p =>
    (ν y)⁻¹ * D.flipMap a γ (Ψ y z p) * ν z
  have hT' : VanKampen.IsCocycleOn univ T' :=
    (IsCocycleOn.map_hom hΨ (D.flipMap a γ)).gauge ν
  have hT : VanKampen.IsCocycleOn univ T :=
    IsCocycleOn.map_hom (isCocycleOn_conjValue W _) _
  have hone : ∀ (b : Bool) {y : M}, y ∉ range (D.copy (!b)) → D.side y = b := by
    intro b y hy
    by_contra hne
    apply hy
    have h : D.side y = !b := by cases b <;> cases h' : D.side y <;> simp_all
    exact h ▸ ⟨_, D.copy_side y⟩
  have key : ∀ (i : Option Bool) {y z : M} (p : Path y z), (∀ t, p t ∈ (univ : Set M)) →
      (∀ t, p t ∈ i.elim (range C.collar) fun b => (range (D.copy (!b)))ᶜ) →
      T _ _ p = T' _ _ p := by
    rintro (_ | b) y z p - hp
    · obtain ⟨s, s', u, u', Γ, rfl, rfl, rfl⟩ := exists_coord p hp
      rw [Path.cast_rfl_rfl]
      obtain ⟨j, hj⟩ := ha (hC.seamMap s)
      obtain ⟨hi, d, hd⟩ := P.path_fold s u j hj
      obtain ⟨hi', d', hd'⟩ := P.path_fold s' u' j
        (hj.trans ⟨(Γ.map continuous_fst).map hC.seamMap.continuous⟩)
      have htw : ∀ (r : C.surface) (w : ℝ) (e : Path (a j) (hC.seamMap r)),
          P.index (D.fold (C.collar (r, w))) = j →
          (SemidirectProduct.inl (D.twist (D.side (C.collar (r, w)))
            (P.conj.trans ((qmk (γ j)).symm.trans (qmk (e.map continuous_subtype_val))))) :
            D.FlipGroup a₀) = ν (C.collar (r, w)) := by
        intro r w e he
        simp only [ν, twist]
        cases D.side (C.collar (r, w))
        · exact map_one _
        · simp only [cond_true, he, reflection]
          rw [← D.inl_crossing_mul_flipElem a γ P.conj j e, mul_assoc, D.flipElem_mul_self,
            mul_one]
      show SemidirectProduct.inl (conjValue W _ _ _) = (ν _)⁻¹ * _ * ν _
      rw [hC.conjValue_collar P.path _ _ hd hd' Γ, map_mul, map_mul, map_inv,
        htw s u d hi, htw s' u' d' hi', h₀ _ fun t => Or.inr ⟨Γ t, rfl⟩, foldValue,
        flipMap_incl]
    · have hside : ∀ t, D.side (p t) = b := fun t => hone b (hp t)
      have hy : D.side y = b := p.source ▸ hside 0
      have hz : D.side z = b := p.target ▸ hside 1
      show SemidirectProduct.inl (conjValue W _ _ _) = (ν y)⁻¹ * _ * ν z
      rw [D.conjValue_liftPotential_of_side P.path b p hy hz fun t => hside t ▸ D.copy_side (p t)]
      simp only [ν, hy, hz]
      cases b
      · simp only [cond_false, inv_one, one_mul, mul_one]
        rw [h₀ _ fun t => .inl (hp t), foldValue, flipMap_incl]
      · simp only [cond_true]
        rw [h₁ _ fun t => .inl (hp t), reflectedValue, foldValue]
        rw [map_mul, map_mul, flipMap_incl, mul_inv_rev, ← map_inv, inv_reflection,
          inv_eq_of_mul_eq_one_right (D.flipElem_mul_self a₀)]
        have hRR : ∀ i, D.flipMap a γ (P.reflection i) * D.flipMap a γ (P.reflection i) = 1 :=
          fun i => by rw [← map_mul, reflection_mul_self, map_one]
        simp only [mul_assoc]
        rw [← mul_assoc (D.flipMap a γ (P.reflection (P.index (D.fold y)))), hRR, one_mul,
          ← mul_assoc (D.flipMap a γ (P.reflection (P.index (D.fold z)))), hRR, one_mul,
          ← mul_assoc, D.flipElem_mul_inl, mul_assoc, D.flipElem_mul_self, mul_one]
  have heq := hT.eq_of_forall_mem
    (W := fun i : Option Bool => i.elim (range C.collar) fun b => (range (D.copy (!b)))ᶜ)
    (by
      rintro (_ | b)
      exacts [C.isOpenEmbedding.isOpen_range, (D.isClosed_range_copy _).isOpen_compl]) hT'
    (fun y _ => by
      by_cases h0 : y ∈ range (D.copy false)
      · by_cases h1 : y ∈ range (D.copy true)
        · exact mem_iUnion.2 ⟨none, hC.mem_range_collar h0 h1⟩
        · exact mem_iUnion.2 ⟨some false, h1⟩
      · exact mem_iUnion.2 ⟨some true, h0⟩)
    key l fun t => mem_univ _
  have hsb : D.side (D.base a₀) = false := by simp [side, D.fold_copy]
  have hW : W (D.base a₀) = Path.Homotopic.Quotient.refl _ := by
    have h : ∀ (x : X) (b : Bool) (h₁ : D.base a₀ = D.copy b a₀) (h₂ : D.base a₀ = D.copy b x),
        x = a₀ → b = false →
        ((P.path x).map (D.copy b)).cast h₁ h₂ = Path.Homotopic.Quotient.refl _ := by
      rintro x b h₁ h₂ rfl rfl
      rw [P.path_base, Path.Homotopic.Quotient.cast_rfl_rfl]
      rfl
    exact h _ _ _ _ (D.fold_copy false _) hsb
  simp only [T, T', ν, hsb, cond_false, inv_one, one_mul, mul_one,
    conjValue_loop W hW, map_inv] at heq
  exact heq.symm

end IsFlipCut.SeamPaths

variable [T2Space M] [PathConnectedSpace X] (hC) (a γ)

include hC

/-- A left inverse on the group of the double, given on the copies and the crossings. -/
theorem IsFlipCut.exists_unflip (ha : ∀ s : D.seam, ∃! j, Joined (a j) s) :
    ∃ (F : FundamentalGroup M (D.base a₀) →* MirrorGroup (D.seamGroups a γ))
      (r : MirrorGroup (D.seamGroups a γ)), r * r = 1 ∧
      (∀ g, F (FundamentalGroup.map (D.copy false) a₀ g) = MirrorGroup.incl _ g) ∧
      (∀ g, F (D.flipHom a₀ (FundamentalGroup.map (D.copy false) a₀ g)) =
        r * MirrorGroup.incl _ g * r) ∧
      (∀ j, F (D.crossing a₀ (a := a j) ((qmk (γ j)).symm.map (D.copy false))) * r =
        MirrorGroup.mirror _ j) ∧
      ∀ g, D.flipMap a γ (F g) = SemidirectProduct.inl g := by
  have ha' : ∀ s : D.seam, ∃ j, Joined (a j) s := fun s => (ha s).exists
  obtain ⟨P⟩ := hC.exists_seamPaths a γ ha
  obtain ⟨Ψ, hΨ, h₀, h₁⟩ := P.exists_gluedValue ha'
  have hh : ∀ {y z : M} (p q : Path y z), p.Homotopic q → Ψ _ _ p = Ψ _ _ q := fun p q hpq =>
    hΨ.2 p q (fun t => mem_univ _) (fun t => mem_univ _) <|
      let g : C(M, ↥(univ : Set M)) := ⟨fun w => ⟨w, mem_univ w⟩, by fun_prop⟩
      Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl) (hpq.map g)
  obtain ⟨F, hF⟩ := VanKampen.exists_monoidHom_of_mul Ψ
    (fun p q => hΨ.1 p q (fun t => mem_univ _) fun t => mem_univ _) hh (D.base a₀)
  refine ⟨F, P.reflection (P.index a₀), P.reflection_mul_self _, fun g => ?_, fun g => ?_,
    fun j => ?_, fun g => ?_⟩
  · induction g using Path.Homotopic.Quotient.ind with | mk l => ?_
    refine (hF (l.map (D.copy false).continuous)).trans ?_
    rw [P.glued_copy_false h₀, conjValue_loop _ P.path_base, map_inv, inv_inv]
  · induction g using Path.Homotopic.Quotient.ind with | mk l => ?_
    let l' : Path (D.base a₀) (D.base a₀) := (l.map (D.copy true).continuous).cast
      (D.copy_seam a₀.2 false true) (D.copy_seam a₀.2 false true)
    have he : D.flipHom a₀ (FundamentalGroup.map (D.copy false) a₀
        (FundamentalGroup.fromPath (qmk l))) = FundamentalGroup.fromPath (qmk l') := by
      refine (D.toPath_flipHom a₀ _).trans ?_
      show D.flipTo a₀ (a := a₀) ((qmk l).map (D.copy false)) = _
      simp only [flipTo, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
      exact congrArg qmk (Path.ext (funext fun t => D.flip_copy false (l t)))
    show F (D.flipHom a₀ (FundamentalGroup.map (D.copy false) a₀
      (FundamentalGroup.fromPath (qmk l)))) = _
    rw [he, hF, P.glued_copy_true h₁ l l' fun t => rfl, conjValue_loop _ P.path_base, map_inv,
      mul_inv_rev, mul_inv_rev, inv_inv, P.inv_reflection, mul_assoc]
  · -- the crossing of a chosen point
    let π : Path (D.base a₀) (D.copy false (a j)) := (γ j).symm.map (D.copy false).continuous
    let π' : Path (D.base a₀) (D.copy false (a j)) :=
      ((γ j).symm.map (D.copy true).continuous).cast (D.copy_seam a₀.2 false true)
        (D.copy_seam (a j).2 false true)
    have hc : D.crossing a₀ (a := a j) ((qmk (γ j)).symm.map (D.copy false)) =
        FundamentalGroup.fromPath (qmk (π'.trans π.symm)) := by
      show (D.flipTo a₀ (a := a j) _).trans (Quotient.symm _) = _
      rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_map,
        Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
      congr 1
      simp only [flipTo, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
      exact congrArg qmk (Path.ext (funext fun t => D.flip_copy false _))
    have hπ : π.symm = (γ j).map (D.copy false).continuous :=
      Path.ext (funext fun t => by simp [π])
    rw [hc, hF, hΨ.1 π' π.symm (fun t => mem_univ _) (fun t => mem_univ _),
      P.glued_copy_true h₁ (γ j).symm π' fun t => rfl, hπ, P.glued_copy_false h₀, conjValue_symm]
    obtain ⟨hi, d, hd⟩ := P.exists_path_seam (a j) (Joined.refl (a j))
    rw [hi]
    set k := FundamentalGroup.fromPath P.conj with hk
    set g := conjValue P.path _ _ (γ j) with hg
    have hmem : k * g ∈ D.seamGroups a γ j := by
      obtain ⟨h, hh', he⟩ : ∃ h ∈ D.seamGroups a γ j,
          FundamentalGroup.fromPath ((P.path (a j)).trans ((qmk (γ j)).trans (P.path a₀).symm)) =
            h * k := by
        refine ⟨_, (FundamentalGroup.mem_peripheralSubgroup_iff_exists_loop _ _ _ _).2 ⟨d, rfl⟩, ?_⟩
        rw [hd, P.path_base, show (Path.Homotopic.Quotient.refl (a₀ : X)).symm =
          Path.Homotopic.Quotient.refl _ from congrArg qmk Path.refl_symm]
        show _ = FundamentalGroup.fromPath (P.conj.trans
          (qmk ((γ j).symm.trans ((d.map continuous_subtype_val).trans (γ j)))))
        simp [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.mk_symm]
      rw [hg, conjValue, he, mul_inv_rev, mul_inv_cancel_left]
      exact inv_mem hh'
    have hc2 := (MirrorGroup.commute_mirror (D.seamGroups a γ) hmem).eq
    rw [map_mul] at hc2
    rw [map_inv, mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv, P.inv_reflection,
      P.inv_reflection, IsFlipCut.SeamPaths.reflection, map_inv, ← hk]
    calc _ = (MirrorGroup.incl _ g)⁻¹ * ((MirrorGroup.incl _ k)⁻¹ *
          (MirrorGroup.mirror _ j * (MirrorGroup.incl _ k * MirrorGroup.incl _ g))) *
          (P.reflection (P.index a₀) * P.reflection (P.index a₀)) := by group
      _ = _ := by rw [P.reflection_mul_self, ← hc2]; group
  · induction g using Path.Homotopic.Quotient.ind with | mk l => ?_
    show D.flipMap a γ (F (FundamentalGroup.fromPath (qmk l))) = _
    rw [hF, map_inv, P.flipMap_glued ha' hΨ h₀ h₁ l, inv_inv]

end LowDimensionalTopology.Doubling

end
