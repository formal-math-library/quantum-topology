/-
Parallel copies of framed pieces and the plumbings between them.
-/
import Canon.Lemmas.Surface.TypeCompact
import Canon.TopologicalFour.Tower.FramedPiece

/-!
# Parallel copies of plumbed pieces

A parallel copy of a piece is its tube restricted to a disc `c + r • D` of the fibre.  If the
fibre discs of the copies of one tube are disjoint and lie in the unit disc, then the copies of
a plumbed family of tubes are plumbed again: every plumbing of the family gives a grid, one
plumbing for each copy of one sheet and each copy of the other, and there are no other
coincidences.  This covers thinning, translation, several parallels at once and passing to a
subfamily.  The tube of `P.copy c r hr` is by definition a copy of the tube of `P`.

## Main definitions and results

* `TopologicalFour.FramedPiece.copy`: the copy of a piece over a disc of the fibre.
* `TopologicalFour.Plumbing.copies`: the grid of plumbings of a family of copies.
* `TopologicalFour.FramedPiece.isCompact_block`: blocks are compact.
-/

open scoped Manifold ContDiff
open Set Metric Topology

noncomputable section

namespace TopologicalFour

/-- A map stays regular after a change of variables with a smooth left inverse. -/
theorem injective_mfderiv_comp_of_leftInverse {EA HA EB HB : Type*} [NormedAddCommGroup EA]
    [NormedSpace ℝ EA] [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} {A : Type*}
    [TopologicalSpace A] [ChartedSpace HA A] [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B]
    [ChartedSpace HB B] {EC HC : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC]
    [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC} {C : Type*} [TopologicalSpace C]
    [ChartedSpace HC C] {f : B → C} {φ : A → B} {ψ : B → A} {p : A}
    (hf : MDifferentiableAt IB IC f (φ p)) (hfi : Function.Injective (mfderiv IB IC f (φ p)))
    (hφ : MDifferentiableAt IA IB φ p) (hψ : MDifferentiableAt IB IA ψ (φ p))
    (hψφ : ∀ x, ψ (φ x) = x) : Function.Injective (mfderiv IA IC (f ∘ φ) p) := by
  have hid : ψ ∘ φ = id := funext hψφ
  have hl : Function.LeftInverse (mfderiv IB IA ψ (φ p)) (mfderiv IA IB φ p) := fun v => by
    have h := mfderiv_comp p hψ hφ
    rw [hid, mfderiv_id] at h
    exact (DFunLike.congr_fun h v).symm
  rw [mfderiv_comp p hf hφ]
  exact hfi.comp hl.injective

/-- The point of the fibre over which the point `a` of the fibre of a copy lies. -/
abbrev offsetMap (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  c + r • a

theorem offsetMap_injective (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : r ≠ 0) :
    Function.Injective (offsetMap c r) := fun _ _ h =>
  smul_right_injective _ hr (add_left_cancel h)

theorem offsetMap_mem_closedBall (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    offsetMap c r a ∈ closedBall c r := by
  rw [mem_closedBall_zero_iff] at ha
  rw [mem_closedBall, dist_eq_norm, offsetMap, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hr.le]
  exact mul_le_of_le_one_right hr.le ha

theorem contMDiff_offsetMap (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (offsetMap c r) :=
  (contDiff_const.add (contDiff_id.const_smul r)).contMDiff

namespace FramedPiece

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- The **parallel copy** of a piece over the disc of radius `r` about `c` in the fibre. -/
def copy (P : FramedPiece M) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 < r) :
    FramedPiece M :=
  { P with
    tube := fun p => P.tube (p.1, offsetMap c r p.2)
    contMDiff_tube := P.contMDiff_tube.comp
      (contMDiff_fst.prodMk ((contMDiff_offsetMap c r).comp contMDiff_snd))
    injective_mfderiv_tube := fun p => by
      refine injective_mfderiv_comp_of_leftInverse
        (φ := fun q : P.carrier × EuclideanSpace ℝ (Fin 2) => (q.1, offsetMap c r q.2))
        (ψ := fun q => (q.1, offsetMap (-(r⁻¹ • c)) r⁻¹ q.2))
        (P.contMDiff_tube.contMDiffAt.mdifferentiableAt (by simp)) (P.injective_mfderiv_tube _)
        ?_ ?_ fun q => Prod.ext rfl ?_
      · exact (contMDiff_fst.prodMk
          ((contMDiff_offsetMap c r).comp contMDiff_snd)).contMDiffAt.mdifferentiableAt (by simp)
      · exact (contMDiff_fst.prodMk
          ((contMDiff_offsetMap _ r⁻¹).comp contMDiff_snd)).contMDiffAt.mdifferentiableAt
            (by simp)
      · simp [offsetMap, smul_add, smul_smul, inv_mul_cancel₀ hr.ne'] }

theorem copy_tube (P : FramedPiece M) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 < r)
    (p : P.carrier × EuclideanSpace ℝ (Fin 2)) :
    (P.copy c r hr).tube p = P.tube (p.1, c + r • p.2) :=
  rfl

/-- The block of a piece is compact. -/
theorem isCompact_block (P : FramedPiece M) : IsCompact P.block := by
  have := P.surface.isOfType.compactSpace
  exact (isCompact_univ.prod (isCompact_closedBall _ _)).image P.contMDiff_tube.continuous

/-- The block of a copy lies in the block of the piece when the disc lies in the unit disc. -/
theorem block_copy_subset (P : FramedPiece M) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (hr : 0 < r)
    (hsub : closedBall c r ⊆ closedBall 0 1) : (P.copy c r hr).block ⊆ P.block := by
  rintro _ ⟨⟨s, u⟩, ⟨-, hu⟩, rfl⟩
  exact ⟨(s, offsetMap c r u), ⟨mem_univ _, hsub (offsetMap_mem_closedBall c hr hu)⟩, rfl⟩

end FramedPiece

namespace Plumbing

variable {M : Type*} {ι : Type*} {S : ι → Type*} [∀ i, TopologicalSpace (S i)]
  [∀ i, ChartedSpace (EuclideanHalfSpace 2) (S i)]
  {t : ∀ i, S i × EuclideanSpace ℝ (Fin 2) → M} (Q : Plumbing t)

/-- A plumbed disc, seen in the surface that carries it under another name. -/
def sheetChart {k : Fin Q.count} {b : Bool} {i : ι} (h : Q.sheet k b = i) :
    EuclideanSpace ℝ (Fin 2) → S i :=
  fun a => h ▸ Q.chart k b a

theorem isOpenEmbedding_sheetChart {k : Fin Q.count} {b : Bool} {i : ι} (h : Q.sheet k b = i) :
    IsOpenEmbedding (Q.sheetChart h) := by
  subst h; exact Q.isOpenEmbedding_chart k b

theorem contMDiff_sheetChart {k : Fin Q.count} {b : Bool} {i : ι} (h : Q.sheet k b = i) :
    ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (Q.sheetChart h) := by
  subst h; exact Q.contMDiff_chart k b

theorem injective_mfderiv_sheetChart {k : Fin Q.count} {b : Bool} {i : ι} (h : Q.sheet k b = i)
    (a : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (mfderiv (𝓡 2) (𝓡∂ 2) (Q.sheetChart h) a) := by
  subst h; exact Q.injective_mfderiv_chart k b a

theorem sigma_sheetChart {k : Fin Q.count} {b : Bool} {i : ι} (h : Q.sheet k b = i)
    (a : EuclideanSpace ℝ (Fin 2)) :
    (⟨i, Q.sheetChart h a⟩ : Σ i, S i) = ⟨Q.sheet k b, Q.chart k b a⟩ := by
  subst h; rfl

theorem eq_sheetChart_of_sigma_eq {k : Fin Q.count} {b : Bool} {i : ι}
    {p : S i × EuclideanSpace ℝ (Fin 2)} {a a' : EuclideanSpace ℝ (Fin 2)}
    (h : (⟨i, p⟩ : Σ i, S i × EuclideanSpace ℝ (Fin 2))
      = ⟨Q.sheet k b, Q.chart k b a, a'⟩) :
    ∃ h' : Q.sheet k b = i, p = (Q.sheetChart h' a, a') := by
  cases h
  exact ⟨rfl, rfl⟩

theorem eq_of_sigma_chart_eq {k k' : Fin Q.count} {b : Bool} {a a' : EuclideanSpace ℝ (Fin 2)}
    (hk : k = k') (h : (⟨Q.sheet k b, Q.chart k b a⟩ : Σ i, S i)
      = ⟨Q.sheet k' b, Q.chart k' b a'⟩) : a = a' := by
  subst hk
  exact (Q.isOpenEmbedding_chart _ _).injective (eq_of_heq (Sigma.mk.inj h).2)

theorem tube_sheetChart {k : Fin Q.count} {i j : ι} (hi : Q.sheet k false = i)
    (hj : Q.sheet k true = j) {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hb : b ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    t i (Q.sheetChart hi a, b) = t j (Q.sheetChart hj b, a) := by
  subst hi hj
  exact Q.tube_eq k a ha b hb

variable {κ : Type*} [Finite κ] (π : κ → ι) (c : κ → EuclideanSpace ℝ (Fin 2))
  (r : κ → ℝ)
  (hr : ∀ x, 0 < r x)

/-- **The grid.**  Copies over disjoint discs of the unit disc of the pieces of a plumbed family
are plumbed: one plumbing for each plumbing of the family and each pair of copies of its two
sheets, and no other coincidences. -/
def copies (hsub : ∀ x, closedBall (c x) (r x) ⊆ closedBall 0 1)
    (hdis : ∀ x y, x ≠ y → π x = π y →
      Disjoint (closedBall (c x) (r x)) (closedBall (c y) (r y))) :
    Plumbing fun x (p : S (π x) × EuclideanSpace ℝ (Fin 2)) =>
      t (π x) (p.1, offsetMap (c x) (r x) p.2) :=
  letI : Fintype {q : Fin Q.count × (Bool → κ) // ∀ b, Q.sheet q.1 b = π (q.2 b)} :=
    Fintype.ofFinite _
  let e := Fintype.equivFin {q : Fin Q.count × (Bool → κ) // ∀ b, Q.sheet q.1 b = π (q.2 b)}
  { count := Fintype.card {q : Fin Q.count × (Bool → κ) // ∀ b, Q.sheet q.1 b = π (q.2 b)}
    sheet := fun n b => (e.symm n).1.2 b
    chart := fun n b a => Q.sheetChart ((e.symm n).2 b)
      (offsetMap (c ((e.symm n).1.2 (!b))) (r ((e.symm n).1.2 (!b))) a)
    isOpenEmbedding_chart := fun n b => (Q.isOpenEmbedding_sheetChart _).comp
      ((Homeomorph.smulOfNeZero (r ((e.symm n).1.2 (!b))) (hr _).ne').trans
        (Homeomorph.addLeft (c ((e.symm n).1.2 (!b))))).isOpenEmbedding
    contMDiff_chart := fun n b => (Q.contMDiff_sheetChart _).comp (contMDiff_offsetMap _ _)
    injective_mfderiv_chart := fun n b a => injective_mfderiv_comp_of_leftInverse
      (ψ := fun a => (r ((e.symm n).1.2 (!b)))⁻¹ • (a - c ((e.symm n).1.2 (!b))))
      ((Q.contMDiff_sheetChart _).contMDiffAt.mdifferentiableAt (by simp))
      (Q.injective_mfderiv_sheetChart _ _)
      ((contMDiff_offsetMap _ _).contMDiffAt.mdifferentiableAt (by simp))
      ((((contDiff_id (n := ∞)).sub contDiff_const).const_smul _).contMDiff.contMDiffAt
        |>.mdifferentiableAt
        (by simp))
      fun x => by rw [offsetMap, add_sub_cancel_left, inv_smul_smul₀ (hr _).ne']
    disjoint_chart := by
      rintro ⟨n, b⟩ ⟨n', b'⟩ hne
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨a, ha, rfl⟩ ⟨a', ha', heq⟩
      refine hne ?_
      have hx : (e.symm n').1.2 b' = (e.symm n).1.2 b := congrArg Sigma.fst heq
      have hz := congrArg (fun z : Σ x, S (π x) =>
        (⟨π z.1, z.2⟩ : Σ i, S i)) heq
      simp only at hz
      rw [Q.sigma_sheetChart, Q.sigma_sheetChart] at hz
      have hk : ((e.symm n').1.1, b') = ((e.symm n).1.1, b) := by
        by_contra hk
        exact Set.disjoint_left.1 (Q.disjoint_chart hk)
          ⟨_, hsub _ (offsetMap_mem_closedBall _ (hr _) ha'), rfl⟩
          ⟨_, hsub _ (offsetMap_mem_closedBall _ (hr _) ha), hz.symm⟩
      obtain ⟨hk₁, rfl⟩ := Prod.mk.inj hk
      have hab : offsetMap (c ((e.symm n').1.2 (!b'))) (r ((e.symm n').1.2 (!b'))) a' =
          offsetMap (c ((e.symm n).1.2 (!b'))) (r ((e.symm n).1.2 (!b'))) a :=
        Q.eq_of_sigma_chart_eq hk₁ hz
      have hy : (e.symm n').1.2 (!b') = (e.symm n).1.2 (!b') := by
        by_contra hy
        refine Set.disjoint_left.1 (hdis _ _ hy ?_) (offsetMap_mem_closedBall _ (hr _) ha')
          (hab ▸ offsetMap_mem_closedBall _ (hr _) ha)
        rw [← (e.symm n').2, ← (e.symm n).2, hk₁]
      have hs : (e.symm n').1.2 = (e.symm n).1.2 := funext fun b'' => by
        cases b' <;> cases b'' <;> assumption
      have hn : n' = n := e.symm.injective (Subtype.ext (Prod.ext hk₁ hs))
      rw [hn]
    tube_eq := fun n a ha b hb =>
      Q.tube_sheetChart ((e.symm n).2 false) ((e.symm n).2 true)
        (hsub _ (offsetMap_mem_closedBall _ (hr _) ha))
        (hsub _ (offsetMap_mem_closedBall _ (hr _) hb))
    eq_or_plumbed := by
      rintro ⟨x, s, u⟩ ⟨y, s', v⟩ hu hv h
      rcases Q.eq_or_plumbed ⟨π x, s, offsetMap (c x) (r x) u⟩
          ⟨π y, s', offsetMap (c y) (r y) v⟩
          (hsub x (offsetMap_mem_closedBall _ (hr x) hu))
          (hsub y (offsetMap_mem_closedBall _ (hr y) hv)) h with
        hxy | ⟨k, b, a, -, a', -, hx, hy⟩
      · left
        have hπ : π x = π y := congrArg Sigma.fst hxy
        have huv : offsetMap (c x) (r x) u = offsetMap (c y) (r y) v :=
          congrArg (fun z : Σ i, S i × EuclideanSpace ℝ (Fin 2) => z.2.2) hxy
        obtain rfl : x = y := by
          by_contra hne
          exact (Set.disjoint_left.1 (hdis x y hne hπ) (offsetMap_mem_closedBall _ (hr x) hu))
            (huv ▸ offsetMap_mem_closedBall _ (hr y) hv)
        obtain rfl : u = v := offsetMap_injective _ (hr x).ne' huv
        obtain rfl : s = s' := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj hxy).2)
        rfl
      · right
        obtain ⟨hb, hxp⟩ := Q.eq_sheetChart_of_sigma_eq hx
        obtain ⟨hb', hyp⟩ := Q.eq_sheetChart_of_sigma_eq hy
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hyp
        have main : ∀ q : {q : Fin Q.count × (Bool → κ) // ∀ b, Q.sheet q.1 b = π (q.2 b)},
            q.1.1 = k → q.1.2 b = x → q.1.2 (!b) = y →
            (⟨x, Q.sheetChart hb (offsetMap (c y) (r y) v), u⟩ :
              Σ x, S (π x) × EuclideanSpace ℝ (Fin 2)) =
              ⟨q.1.2 b, Q.sheetChart (q.2 b)
                (offsetMap (c (q.1.2 (!b))) (r (q.1.2 (!b))) v), u⟩ ∧
            (⟨y, Q.sheetChart hb' (offsetMap (c x) (r x) u), v⟩ :
              Σ x, S (π x) × EuclideanSpace ℝ (Fin 2)) =
              ⟨q.1.2 (!b), Q.sheetChart (q.2 (!b))
                (offsetMap (c (q.1.2 (!!b))) (r (q.1.2 (!!b))) u), v⟩ := by
          rintro ⟨⟨k', g⟩, hq⟩ rfl rfl rfl
          cases b <;> exact ⟨rfl, rfl⟩
        have hq : ∀ b', Q.sheet k b' = π (if b' = b then x else y) := fun b' => by
          cases b <;> cases b' <;> simpa
        obtain ⟨q, h₁, h₂, h₃⟩ : ∃ q : {q : Fin Q.count × (Bool → κ) //
            ∀ b, Q.sheet q.1 b = π (q.2 b)}, q.1.1 = k ∧ q.1.2 b = x ∧ q.1.2 (!b) = y :=
          ⟨⟨(k, fun b' => if b' = b then x else y), hq⟩, rfl, if_pos rfl,
            if_neg (Bool.not_ne_self b)⟩
        obtain ⟨n, rfl⟩ := e.symm.surjective q
        exact ⟨n, b, v, hv, u, hu, main _ h₁ h₂ h₃⟩ }

end Plumbing

end TopologicalFour
