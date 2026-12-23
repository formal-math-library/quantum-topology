/-
The class of vertical strands with a small twisting circle round some of them.
-/
import Canon.Lemmas.StatementNotions.BlowDown.RingTurns
import Canon.Lemmas.StatementNotions.BlowDown.RingBends
import Canon.Lemmas.StatementNotions.BlowDown.RingShrink
import Canon.Lemmas.FiniteTypeFoundations.QTangle.TwistedCircle

/-!
# The class of an encircled cable

Vertical strands, the leftmost of which pass through a small horizontal circle framed with `ε`
turns, form a member of the class of the cable untwisted `ε` times and followed by the twisted
circle, beside vertical strands.

## Main results

* `StatementNotions.BlowDown.isClassOf_encircled`
-/

open Set Real Filter
open CategoryTheory MonoidalCategory
open scoped ContDiff Topology
open TangleB (Curve.graphRays Curve.graphFrames)

noncomputable section

namespace StatementNotions.BlowDown

open TangleB (FramedHom RibbonCat)
open TangleB.FramedHom (stacking strands)
open TangleB.RibbonCat (ofList pt twistWordAut twistedCircle)

/-- A class is unchanged by equalities of its words. -/
theorem isClassOf_of_heq {u v u' v' : List Bool} (hu : u = u') (hv : v = v')
    {f : FramedHom u v} {f' : FramedHom u' v'} (h : HEq f f') {a c : ℕ} {T : FramedTangleB a c}
    (hf : f.IsClassOf T) : f'.IsClassOf T := by
  subst hu hv
  rwa [← eq_of_heq h]

/-- Composing with morphisms whose classes are vertical strands changes nothing. -/
theorem real_conj_heq {X Y Z W : RibbonCat} (hXY : @Eq (List Bool) X Y)
    (hZW : @Eq (List Bool) Z W) {p : X ⟶ Y} {q : Z ⟶ W}
    (hp : HEq (stacking.real p) (strands X)) (hq : HEq (stacking.real q) (strands Z))
    (f : Y ⟶ Z) : HEq (stacking.real (p ≫ f ≫ q)) (stacking.real f) := by
  rw [stacking.real_comp, stacking.real_comp]
  have key : ∀ {x y z t : List Bool}, x = y → z = t → ∀ (p : FramedHom x y) (q : FramedHom z t)
      (f : FramedHom y z), HEq p (strands x) → HEq q (strands z) →
      HEq (stacking.comp p (stacking.comp f q)) f := by
    rintro x y z t rfl rfl p q f hp hq
    rw [eq_of_heq hp, eq_of_heq hq, stacking.comp_strands, stacking.strands_comp]
  exact key hXY hZW _ _ _ hp hq

/-- The right unit isomorphism is the class of vertical strands. -/
theorem rightUnitor_heq (u : RibbonCat) :
    HEq (stacking.real (ρ_ u).hom) (strands (u ⊗ 𝟙_ RibbonCat : RibbonCat)) ∧
      HEq (stacking.real (ρ_ u).inv) (strands u) :=
  ⟨stacking.model.eval_ofEq (List.append_nil _),
    stacking.model.eval_ofEq (List.append_nil _).symm⟩

/-- The associativity isomorphism is the class of vertical strands. -/
theorem associator_heq (u v w : RibbonCat) :
    HEq (stacking.real (α_ u v w).hom) (strands ((u ⊗ v) ⊗ w : RibbonCat)) ∧
      HEq (stacking.real (α_ u v w).inv) (strands (u ⊗ v ⊗ w : RibbonCat)) :=
  ⟨stacking.model.eval_ofEq (List.append_assoc _ _ _),
    stacking.model.eval_ofEq (List.append_assoc _ _ _).symm⟩

variable {cable : List (ℝ × Bool)} {x₀ r ρ H : ℝ}

/-- The member is vertical and flat near the five levels that bound its four slabs. -/
theorem IsRingRoom.member_vertical_flat (hr : IsRingRoom cable x₀ r ρ H) (ε : ℤ) {x : ℝ}
    (hx : x = 0 ∨ x = 1 / 5 ∨ x = 3 / 8 ∨ x = 5 / 8 ∨ x = 1) :
    (hr.isCableRing_member ε).tangle.toTangleB.IsVerticalAt (H * x) ∧
      (hr.isCableRing_member ε).tangle.IsFlatAt (H * x) := by
  have hH := hr.height_pos
  have key : ∀ z, |z - H * x| < H / 100 → z / H ∈ flatLevels ∧
      (z / H < 1 / 4 ∨ z / H ∈ Ioo (1 / 3 : ℝ) (2 / 3) ∨ 3 / 4 < z / H) := fun z hz => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hz
    have l1 : x - 1 / 100 < z / H := by rw [lt_div_iff₀ hH]; linarith
    have l2 : z / H < x + 1 / 100 := by rw [div_lt_iff₀ hH]; linarith
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨Or.inl (Or.inl (mem_Iio.2 (by linarith))), Or.inl (by linarith)⟩
    · exact ⟨Or.inl (Or.inr ⟨by linarith, by linarith⟩), Or.inl (by linarith)⟩
    · exact ⟨Or.inl (Or.inr ⟨by linarith, by linarith⟩),
        Or.inr (Or.inl ⟨by linarith, by linarith⟩)⟩
    · exact ⟨Or.inr (mem_Ioi.2 (by linarith)), Or.inr (Or.inl ⟨by linarith, by linarith⟩)⟩
    · exact ⟨Or.inr (mem_Ioi.2 (by linarith)), Or.inr (Or.inr (by linarith))⟩
  exact ⟨⟨H / 100, by positivity, fun j hj hz =>
      hr.member_vertical ε hj (key _ hz).1 (key _ hz).2⟩,
    ⟨H / 100, by positivity, fun q hq hz => hr.member_flat ε hq (key _ hz).1⟩⟩

/-- **The class of the member.** -/
theorem IsRingRoom.isClassOf_member (hr : IsRingRoom cable x₀ r ρ H) (ε : ℤ) :
    (stacking.real ((twistWordAut (cable.map Prod.snd) ^ (-ε)).hom ≫
      twistedCircle ε (cable.map Prod.snd))).IsClassOf (hr.isCableRing_member ε).tangle := by
  have hH := hr.height_pos
  obtain ⟨w, hw⟩ : ∃ w, cable.map Prod.snd = w := ⟨_, rfl⟩
  set M := (hr.isCableRing_member ε).tangle with hM
  obtain ⟨v0, f0⟩ := hr.member_vertical_flat ε (x := 0) (Or.inl rfl)
  obtain ⟨v1, f1⟩ := hr.member_vertical_flat ε (x := 1 / 5) (Or.inr (Or.inl rfl))
  obtain ⟨v2, f2⟩ := hr.member_vertical_flat ε (x := 3 / 8) (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨v3, f3⟩ :=
    hr.member_vertical_flat ε (x := 5 / 8) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  obtain ⟨v4, f4⟩ := hr.member_vertical_flat ε (x := 1) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hh : H * 1 ≤ M.height := (mul_one H).le
  obtain ⟨a₀, c₀, X₀, h₀⟩ := FramedTangleB.exists_isSlabOf (T := M) (by simp)
    (show H * 0 < H * (1 / 5) by linarith) (le_trans (by linarith) hh) v0 v1 f0 f1
  obtain ⟨a₁, c₁, X₁, h₁⟩ := FramedTangleB.exists_isSlabOf (T := M) (by linarith)
    (show H * (1 / 5) < H * (3 / 8) by linarith) (le_trans (by linarith) hh) v1 v2 f1 f2
  obtain ⟨a₂, c₂, X₂, h₂⟩ := FramedTangleB.exists_isSlabOf (T := M) (by linarith)
    (show H * (3 / 8) < H * (5 / 8) by linarith) (le_trans (by linarith) hh) v2 v3 f2 f3
  obtain ⟨a₃, c₃, X₃, h₃⟩ := FramedTangleB.exists_isSlabOf (T := M) (by linarith)
    (show H * (5 / 8) < H * 1 by linarith) hh v3 v4 f3 f4
  obtain ⟨b₁, d₁, Y₁, k₁⟩ := FramedTangleB.exists_isSlabOf (T := M) (by linarith)
    (show H * (1 / 5) < H * 1 by linarith) hh v1 v4 f1 f4
  obtain ⟨b₂, d₂, Y₂, k₂⟩ := FramedTangleB.exists_isSlabOf (T := M) (by linarith)
    (show H * (3 / 8) < H * 1 by linarith) hh v2 v4 f2 f4
  -- the four slabs
  have c0 : (stacking.real (twistWordAut w ^ (-ε)).hom).IsClassOf X₀ := by
    have h := hr.isClassOf_lower ε (X := X₀) (by rwa [mul_zero,
      show H * (1 / 5) = H / 5 by ring] at h₀)
    rw [List.map_nil, stacking.strands_nil_tensor, hw] at h
    exact isClassOf_of_heq (List.append_nil _) (List.append_nil _)
      (stacking.tensor_strands_nil _) h
  have c1 : (stacking.real (ofList w ◁ TangleB.RibbonCat.cup false)).IsClassOf X₁ := by
    have h := hr.isClassOf_bend ε false (za := 1 / 5) (zb := 3 / 8) (by norm_num) (by norm_num)
      (fun x hx => Or.inl (Or.inr ⟨by linarith [hx.1], by linarith [hx.2]⟩)) (by norm_num) h₁
    rw [hw] at h
    have e : stacking.real (ofList w ◁ TangleB.RibbonCat.cup false) =
        stacking.slabClass ⟨w, bendGen false, []⟩ := by
      rw [stacking.real_whiskerLeft, stacking.real_cup]
      exact congrArg _ (eq_of_heq (stacking.tensor_strands_nil _)).symm
    rwa [e]
  have c2 : (stacking.real ((α_ (ofList w) (pt false) (pt true)).inv ≫
      (show ofList w ⊗ pt false ⟶ ofList w ⊗ pt false from
        (twistWordAut (w ++ [false]) ^ ε).hom) ▷ pt true ≫
      (α_ (ofList w) (pt false) (pt true)).hom)).IsClassOf X₂ := by
    have h := hr.isClassOf_middle ε (X := X₂) (by rwa [show H * (3 / 8) = 3 * H / 8 by ring,
      show H * (5 / 8) = 5 * H / 8 by ring] at h₂)
    rw [List.map_nil, stacking.strands_nil_tensor] at h
    have key : ∀ w', w' = w ++ [false] →
        (stacking.tensor (stacking.real (twistWordAut w' ^ ε).hom) (strands [true])).IsClassOf X₂ →
        (stacking.tensor (stacking.real (twistWordAut (w ++ [false]) ^ ε).hom)
          (strands [true])).IsClassOf X₂ := by
      rintro w' rfl h
      exact h
    have h' := key _ (by simp [hw]) h
    refine isClassOf_of_heq (List.append_assoc w [false] [true])
      (List.append_assoc w [false] [true])
      (HEq.symm ((real_conj_heq (List.append_assoc w [false] [true]).symm
        (List.append_assoc w [false] [true]) (associator_heq _ _ _).2 (associator_heq _ _ _).1
        _).trans (heq_of_eq (stacking.real_whiskerRight _ (pt true))))) h'
  have c3 : (stacking.real (ofList w ◁ TangleB.RibbonCat.cap' false)).IsClassOf X₃ := by
    have h := hr.isClassOf_bend ε true (za := 5 / 8) (zb := 1) (by norm_num) le_rfl
      (fun x hx => Or.inr (mem_Ioi.2 (by linarith [hx.1]))) (by norm_num) h₃
    rw [hw] at h
    have e : stacking.real (ofList w ◁ TangleB.RibbonCat.cap' false) =
        stacking.slabClass ⟨w, bendGen true, []⟩ := by
      rw [stacking.real_whiskerLeft, TangleB.RibbonCat.cap'_false, stacking.real_cap]
      exact congrArg _ (eq_of_heq (stacking.tensor_strands_nil _)).symm
    rwa [e]
  -- the composites
  have d2 := stacking.isClassOf_comp c2 c3 (h₂.isProduct h₃ k₂ (by linarith) (by linarith))
  have d1 := stacking.isClassOf_comp c1 d2 (h₁.isProduct k₂ k₁ (by linarith) (by linarith))
  rw [← stacking.real_comp, ← stacking.real_comp] at d1
  have d1' := isClassOf_of_heq (List.append_nil w) (List.append_nil w)
    (real_conj_heq (List.append_nil w).symm (List.append_nil w) (rightUnitor_heq (ofList w)).2
      (rightUnitor_heq (ofList w)).1 _).symm d1
  have hM' : M.IsSlabOf M (H * 0) (H * 1) := by
    rw [mul_zero, mul_one]
    exact FramedTangleB.isSlabOf_self M
  have d0 := stacking.isClassOf_comp c0 d1'
    (h₀.isProduct k₁ hM' (by linarith) (by linarith))
  erw [← stacking.real_comp] at d0
  have key : ∀ {A B C D E F G : RibbonCat} (l : A ⟶ B) (p : B ⟶ C) (t : C ⟶ D) (q : D ⟶ E)
      (r : E ⟶ F) (s : F ⟶ G), (l ≫ (p ≫ t ≫ q) ≫ r) ≫ s = l ≫ p ≫ t ≫ q ≫ r ≫ s := by
    intros
    simp only [Category.assoc]
  subst hw
  exact (congrArg (fun g => (stacking.real ((twistWordAut (cable.map Prod.snd) ^ (-ε)).hom ≫
    (ρ_ (ofList (cable.map Prod.snd))).inv ≫ g)).IsClassOf M) (key _ _ _ _ _ _)).mp d0

/-- The velocity of the horizontal circle run in the sense `ε`. -/
theorem deriv_ringPoint_sense (x₀ r z : ℝ) (ε : ℤ) (s : ℝ) :
    deriv (fun s => ringPoint x₀ r z (ε * s)) s = (2 * π * r * ε) •
      (-sin (2 * π * (ε * s)), cos (2 * π * (ε * s)), (0 : ℝ)) := by
  have h := (hasDerivAt_ringPoint x₀ r z (ε * s)).scomp s ((hasDerivAt_id' s).const_mul (ε : ℝ))
  exact h.deriv.trans (by rw [smul_smul, mul_one, mul_comm (ε : ℝ)])

variable {a k : ℕ}

/-- **The class of an encircled cable.**  Vertical strands of which those of the cable pass
through a small horizontal circle framed with `ε` turns have the class of the cable with `-ε`
twists followed by the twisted circle, beside the other strands. -/
theorem isClassOf_encircled {X : FramedTangleB a k} {cable Rc : List (ℝ × Bool)}
    {x₀ r d H : ℝ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hsort : (cable ++ Rc).Pairwise fun q q' => q.1 < q'.1)
    (hC : ∀ q ∈ cable, |q.1 - x₀| < r) (hRc : ∀ q ∈ Rc, x₀ + r < q.1 ∧ q.1 < X.width)
    (hr : 0 < r) (hr1 : r < 1) (hrx : r < x₀) (hxW : x₀ + r < X.width) (hd : 0 < d)
    (hH : 0 < H) (hh : X.height = H)
    (hoc : X.toTangleB.orientedCarrier = ringRays x₀ r (H / 2) ε ∪
      ⋃ b ∈ cable ++ Rc, Curve.graphRays H (fun _ => (b.1, 0)) b.2)
    (hfr : X.framing = ringFrames x₀ r (H / 2) d ε ∪
      ⋃ b ∈ cable ++ Rc, Curve.graphFrames H (fun _ => (b.1, 0)) fun _ => 0) :
    (TangleB.FramedHom.stacking.tensor
      (TangleB.FramedHom.stacking.real ((TangleB.RibbonCat.twistWordAut (cable.map Prod.snd) ^
        (-ε)).hom ≫ TangleB.RibbonCat.twistedCircle ε (cable.map Prod.snd)))
      (TangleB.FramedHom.strands (Rc.map Prod.snd))).IsClassOf X := by
  -- a thin shell round the cable
  obtain ⟨ρ, ⟨hcab, hright, h1, h2, h3, h4⟩, hρ⟩ : ∃ ρ : ℝ, ((∀ q ∈ cable, |q.1 - x₀| < r - 2 * ρ) ∧
      (∀ q ∈ Rc, x₀ + r + 2 * ρ < q.1) ∧ 2 * ρ < r ∧ r + 2 * ρ < 1 ∧ r + 2 * ρ < x₀ ∧
      x₀ + r + 2 * ρ < X.width) ∧ 0 < ρ := by
    have lim : ∀ {f : ℝ → ℝ} {b : ℝ}, Continuous f → f 0 < b → ∀ᶠ ρ in 𝓝 (0 : ℝ), f ρ < b :=
      fun hf h => hf.continuousAt.eventually (gt_mem_nhds h)
    have hev : ∀ᶠ ρ in 𝓝 (0 : ℝ), (∀ q ∈ cable, |q.1 - x₀| < r - 2 * ρ) ∧
        (∀ q ∈ Rc, x₀ + r + 2 * ρ < q.1) ∧ 2 * ρ < r ∧ r + 2 * ρ < 1 ∧ r + 2 * ρ < x₀ ∧
        x₀ + r + 2 * ρ < X.width := by
      refine (((List.finite_toSet cable).eventually_all).2 fun q hq => ?_).and
        ((((List.finite_toSet Rc).eventually_all).2 fun q hq => lim (by fun_prop)
          (by simpa using (hRc q hq).1)).and
        ((lim (by fun_prop) (by simpa using hr)).and
          ((lim (by fun_prop) (by simpa using hr1)).and
            ((lim (by fun_prop) (by simpa using hrx)).and
              (lim (by fun_prop) (by simpa using hxW))))))
      exact (lim (f := fun ρ => |q.1 - x₀| + 2 * ρ) (by fun_prop) (by simpa using hC q hq)).mono
        fun ρ hρ => by linarith
    exact ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin :
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), _).exists
  obtain ⟨hsC, hsR, -⟩ := List.pairwise_append.1 hsort
  have hroom : IsRingRoom cable x₀ r ρ H := ⟨hsC, hcab, ⟨hρ, h1⟩, h2, h3, hH⟩
  obtain ⟨hM, hcl⟩ := hroom.isClassOf_ring hε hd (hroom.isClassOf_member ε)
  -- the strands on the right
  have hgR := List.pairwise_iff_get.1 hsR
  set W₁ := x₀ + r + 2 * ρ with hW₁
  have bR : TangleB.IsGraphBraid (X.width - W₁) H
      fun (i : Fin Rc.length) (_ : ℝ) => ((Rc.get i).1 - W₁, (0 : ℝ)) :=
    { width_pos := by linarith
      height_pos := hH
      contDiff := fun _ => contDiff_const
      mem := fun i _ _ => ⟨by linarith [hright _ (List.get_mem Rc i)],
        by linarith [(hRc _ (List.get_mem Rc i)).2], by norm_num, by norm_num⟩
      bot := fun _ => rfl
      top := fun _ => rfl
      inj := fun i j _ _ e => by
        by_contra hij
        have e' : (Rc.get i).1 - W₁ = (Rc.get j).1 - W₁ := congrArg Prod.fst e
        rcases lt_or_gt_of_ne hij with h | h
        · linarith [hgR i j h]
        · linarith [hgR j i h] }
  have kR : (strands (List.ofFn fun i : Fin Rc.length => (Rc.get i).2)).IsClassOf
      (FramedTangleB.graphBraid bR (TangleB.isGraphFraming_zero H) fun i => (Rc.get i).2) := by
    have hS := TangleB.FramedHom.isClassOf_strands_of_forall_mem_orientedCarrier
      (FramedTangleB.graphBraid_isBlackboard bR fun i => (Rc.get i).2) (fun q hq => by
        have hq' : q ∈ (bR.tangle fun i => (Rc.get i).2).orientedCarrier := hq
        rw [bR.orientedCarrier_tangle] at hq'
        obtain ⟨i, z, -, κ, -, rfl⟩ := mem_iUnion.1 hq'
        simp only [deriv_const, Prod.smul_mk, smul_eq_mul, Prod.fst_zero, Prod.snd_zero, mul_zero,
          and_self])
    have hb : (FramedTangleB.graphBraid bR (TangleB.isGraphFraming_zero H)
        fun i => (Rc.get i).2).botWord = List.ofFn fun i : Fin Rc.length => (Rc.get i).2 :=
      bR.botWord_tangle_ofFn _ fun i j hij => by
        show (Rc.get i).1 - W₁ < (Rc.get j).1 - W₁
        linarith [hgR i j hij]
    rwa [hb] at hS
  have hsnd : (List.ofFn fun i : Fin Rc.length => (Rc.get i).2) = Rc.map Prod.snd :=
    (List.map_ofFn (f := Rc.get) (g := Prod.snd)).symm.trans
      (congrArg (List.map Prod.snd) (List.ofFn_get Rc))
  rw [hsnd] at kR
  have hsp : ∀ x : ℝ, TangleB.Curve.spunPath x₀ x (fun _ => (0 : ℝ)) = fun _ => (x, 0) :=
    fun x => funext fun _ => by simp [TangleB.Curve.spunPath]
  refine stacking.isClassOf_tensor hcl kR ⟨⟨rfl, hh, ?_, ?_⟩, ?_⟩
  · show X.width = W₁ + (X.width - W₁)
    ring
  · have hray : {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) | ∃ s κ : ℝ, 0 < κ ∧
        q = (ringPoint x₀ r (H / 2) (ε * s),
          κ • deriv (fun s => ringPoint x₀ r (H / 2) (ε * s)) s)} =
        ringRays x₀ r (H / 2) ε := by
      have hεr : (ε : ℝ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
      ext q
      constructor
      · rintro ⟨s, κ, hκ, rfl⟩
        refine ⟨ε * s, κ * (2 * π * r), by positivity, Prod.ext rfl ?_⟩
        show _ • _ = _
        rw [deriv_ringPoint_sense, smul_smul]
        simp only [mul_assoc]
      · rintro ⟨t, κ, hκ, rfl⟩
        refine ⟨ε * t, κ / (2 * π * r), div_pos hκ (by positivity), ?_⟩
        rw [deriv_ringPoint_sense, show (ε : ℝ) * (ε * t) = t by rw [← mul_assoc, hεr, one_mul],
          smul_smul]
        congr 2
        field_simp
    rw [hoc, hM.orientedCarrier_tangle]
    show _ = _ ∪ (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (W₁, 0, 0), q.2)) ''
      (bR.tangle fun i => (Rc.get i).2).orientedCarrier
    rw [bR.orientedCarrier_tangle, image_iUnion, hray]
    simp only [TangleB.Curve.image_graphRays_add, Prod.mk_add_mk, sub_add_cancel, add_zero]
    rw [← TangleB.biUnion_mem_list_eq_iUnion_get Rc
      fun q => Curve.graphRays H (fun _ => (q.1, 0)) q.2]
    simp only [hsp]
    ext q
    simp only [mem_union, mem_iUnion, List.mem_append, exists_prop]
    grind
  · have hring : {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) |
        ∃ s, q = (ringPoint x₀ r (H / 2) (ε * s), ringField r d ε (ε * s))} =
        ringFrames x₀ r (H / 2) d ε := by
      have hεr : (ε : ℝ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
      ext q
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨ε * s, rfl⟩
      · rintro ⟨t, rfl⟩
        refine ⟨ε * t, ?_⟩
        rw [show (ε : ℝ) * (ε * t) = t by rw [← mul_assoc, hεr, one_mul]]
    rw [hfr, hM.framing_tangle]
    show _ = _ ∪ (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (W₁, 0, 0), q.2)) ''
      (FramedTangleB.graphBraid bR (TangleB.isGraphFraming_zero H) fun i => (Rc.get i).2).framing
    rw [FramedTangleB.framing_graphBraid, image_iUnion, hring]
    simp only [TangleB.Curve.image_graphFrames_add, Prod.mk_add_mk, sub_add_cancel, add_zero]
    rw [← TangleB.biUnion_mem_list_eq_iUnion_get Rc
      fun q => Curve.graphFrames H (fun _ => (q.1, 0)) fun _ => 0]
    simp only [hsp]
    ext q
    simp only [mem_union, mem_iUnion, List.mem_append, exists_prop]
    grind

end StatementNotions.BlowDown

end
