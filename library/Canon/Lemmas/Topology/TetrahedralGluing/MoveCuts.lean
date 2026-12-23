/-
The space cut off at roots along moves of rooted gluings.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.CornerCut
import Canon.Lemmas.Topology.TetrahedralGluing.Hausdorff
import Canon.Lemmas.Topology.TetrahedralGluing.MoveTwoThree

/-!
# Moves keep the space cut off at roots

Relabellings, 2–3 moves and 1–4 moves give homeomorphisms of the glued spaces that are affine
near the roots, so the height over the roots pulls back to conical heights and the spaces cut
off at the roots of rooted gluings joined by moves are homeomorphic.
-/

open Equiv Set

noncomputable section

namespace TetrahedralGluing

variable {σ σ' : Type} {K : TetrahedralGluing σ} {L : TetrahedralGluing σ'} {S : Set K.EndPair}
  {S' : Set L.EndPair}

/-- The sum of three coordinates is at most one. -/
theorem add_add_le_one (x : stdSimplex ℝ (Fin 4)) {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : x a + x b + x c ≤ 1 := by
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a, b, c})
    fun i _ _ => x.2.1 i
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, x.2.2] at this
  change x a + (x b + x c) ≤ 1 at this
  linarith

/-- The sum of two coordinates is at most one. -/
theorem add_le_one (x : stdSimplex ℝ (Fin 4)) {a b : Fin 4} (hab : a ≠ b) : x a + x b ≤ 1 := by
  obtain ⟨c, hc, hc'⟩ : ∃ c, a ≠ c ∧ b ≠ c := by revert a b; decide
  linarith [add_add_le_one x hab hc hc', stdSimplex.zero_le x c]

/-- The height pulled back by a map is conical if, near each root, the distance from a root of
the image is homogeneous and comparable to the distance, and the height is great only there. -/
theorem isConicalHeight_comp {φ : L.space → K.space} (hφ : Continuous φ)
    (δ : σ' → Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hδ : ∀ t a (r : ℝ) x, 0 ≤ r → δ t a (coneScale a r x) = r * δ t a x)
    (hnear : ∀ t a (x : stdSimplex ℝ (Fin 4)), L.AtRoot S' t a → 3 / 4 ≤ x a →
      (2 / 3 * (1 - x a) ≤ δ t a x ∧ δ t a x ≤ 2 * (1 - x a)) ∧
        ∃ t' a', ∃ y : stdSimplex ℝ (Fin 4), φ (Quot.mk _ ⟨t, x⟩) = Quot.mk _ ⟨t', y⟩ ∧
          K.AtRoot S t' a' ∧ 1 - y a' = δ t a x)
    (hfar : ∀ t (x : stdSimplex ℝ (Fin 4)), ∃ t', ∃ y : stdSimplex ℝ (Fin 4),
      φ (Quot.mk _ ⟨t, x⟩) = Quot.mk _ ⟨t', y⟩ ∧
        ∀ a', K.AtRoot S t' a' → 7 / 8 < y a' → ∃ a, L.AtRoot S' t a ∧ 3 / 4 ≤ x a) :
    L.IsConicalHeight S' fun z => K.rootHeight S (φ z) := by
  have val : ∀ t a (x : stdSimplex ℝ (Fin 4)), L.AtRoot S' t a → 3 / 4 ≤ x a →
      1 - K.rootHeight S (φ (Quot.mk _ ⟨t, x⟩)) = δ t a x := fun t a x ha hx => by
    obtain ⟨⟨-, h2⟩, t', a', y, hy, ha', he⟩ := hnear t a x ha hx
    rw [hy, ← he]
    show 1 - K.pieceHeight S ⟨t', y⟩ = _
    rw [K.pieceHeight_eq S ⟨t', y⟩ ha' (show 1 / 2 ≤ y a' by linarith)]
  refine ⟨(K.continuous_rootHeight S).comp hφ, fun t a x ha hx r hr hr1 h => ?_,
    fun t a x ha hx => val t a x ha hx ▸ (hnear t a x ha hx).1, fun t x h => ?_⟩
  · have h1 : r * (1 - x a) ≤ 1 * (1 - x a) :=
      mul_le_mul_of_nonneg_right hr1 (sub_nonneg.2 (stdSimplex.le_one x a))
    have h2 := one_sub_coneScale a r x
    rw [val t a ⟨_, h⟩ ha (show 3 / 4 ≤ coneScale a r x a by linarith), val t a x ha hx]
    exact hδ t a r x hr
  · obtain ⟨t', y, hy, hb⟩ := hfar t x
    rw [hy] at h
    by_contra hno
    exact absurd h (not_lt.2 ((K.pieceHeight_le_iff S ⟨t', y⟩ (by norm_num)).2 fun a' ha' =>
      not_lt.1 fun hlt => hno (hb a' ha' hlt)))

/-- A homeomorphism that pulls the height back to a conical height gives one of the cuts. -/
theorem nonempty_homeomorph_cut (φ : L.space ≃ₜ K.space)
    (h : L.IsConicalHeight S' fun z => K.rootHeight S (φ z)) :
    Nonempty ({z : K.space // K.rootHeight S z ≤ 2 / 3} ≃ₜ
      {z : L.space // L.rootHeight S' z ≤ 2 / 3}) := by
  obtain ⟨α⟩ := (K.isConicalHeight_rootHeight S).nonempty_homeomorph
  obtain ⟨β⟩ := h.nonempty_homeomorph
  exact ⟨(α.trans (φ.subtype fun _ => Iff.rfl).symm).trans β.symm⟩

section Ports

open Patch

variable {τ α α' B : Type} {P : Patch α B} {Q : Patch α' B} (C : Context τ B)

/-- A map to an assembled gluing respects another with the same surroundings if it respects the
inner faces and keeps the faces of the surroundings and at the ports. -/
theorem apply_eq_of_ports (F : (Σ _ : τ ⊕ α', stdSimplex ℝ (Fin 4)) → (P.assemble C).space)
    (hport : ∀ (z : τ × Fin 4 ⊕ B) (x : stdSimplex ℝ (Fin 4)), x (portLabel z) = 0 →
      F ⟨(Q.embed z).1.1, relabelPoint (Q.embed z).2⁻¹ x⟩ =
        Quot.mk _ ⟨(P.embed z).1.1, relabelPoint (P.embed z).2⁻¹ x⟩)
    (hin : ∀ i g : α' × Fin 4, Q.partner (.inl i) = .inl g → ∀ x : stdSimplex ℝ (Fin 4),
      x i.2 = 0 → F ⟨.inr i.1, x⟩ = F ⟨.inr g.1, relabelPoint (Q.map (.inl i))⁻¹ x⟩)
    {p q : Σ _ : τ ⊕ α', stdSimplex ℝ (Fin 4)} (h : (Q.assemble C).Glued p q) : F p = F q := by
  refine apply_eq_of_glued _ F (fun f x hx => ?_) h
  rcases hc : Q.classify f with ⟨z, π⟩ | ⟨g, π⟩
  · obtain rfl : (Q.embed z).1 = f := congrArg Prod.fst (Q.embed_of_classify hc)
    obtain ⟨h1, h2⟩ := Q.assemble_embed C z
    set w := relabelPoint (Q.embed z).2 x
    have hw : w (portLabel z) = 0 := (congrArg x (Q.embed_label z)).trans hx
    have hw' : relabelPoint (C.map z)⁻¹ w (portLabel (C.partner z)) = 0 := by
      show w ((C.map z)⁻¹ (portLabel (C.partner z))) = 0
      rw [← C.map_self, Perm.coe_inv, symm_apply_apply, hw]
    have hwx : x = relabelPoint (Q.embed z).2⁻¹ w := by ext c; simp [w]
    rw [h1, h2]
    calc F ⟨(Q.embed z).1.1, x⟩
        = Quot.mk _ ⟨(P.embed z).1.1, relabelPoint (P.embed z).2⁻¹ w⟩ :=
          (congrArg (fun y => F ⟨(Q.embed z).1.1, y⟩) hwx).trans (hport z w hw)
      _ = Quot.mk _ ⟨(P.embed (C.partner z)).1.1,
            relabelPoint (P.embed (C.partner z)).2⁻¹ (relabelPoint (C.map z)⁻¹ w)⟩ := by
          obtain ⟨k1, k2⟩ := P.assemble_embed C z
          rw [mk_eq_mk_partner _ (P.embed z).1 _ (by
            show w ((P.embed z).2⁻¹ (P.embed z).1.2) = 0
            rw [← P.embed_label z, Perm.coe_inv, symm_apply_apply, hw]), k1, k2]
          refine congrArg (fun y => Quot.mk _ (Sigma.mk _ y)) ?_
          ext c
          simp
      _ = _ := by
          rw [← hport _ _ hw']
          refine congrArg (fun y => F ⟨(Q.embed (C.partner z)).1.1, y⟩) ?_
          ext c
          simp [w]
  · obtain ⟨t | s, a⟩ := f
    · simp [classify] at hc
    cases hp : Q.partner (.inl (s, a)) with
    | inr b => simp [classify, hp] at hc
    | inl k =>
      obtain ⟨h1, h2⟩ := Q.assemble_inner C hp
      rw [h1, h2]
      exact hin (s, a) k hp x hx

end Ports

open Patch

section Cone

variable {τ : Type} (C : Context τ (Fin 4))

/-- The point of the tetrahedron that is a point of the cone over its face `a`. -/
def centreConePoint (a : Fin 4) (y : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨fun c => if c = a then y a / 4 else y c + y a / 4, by
    refine ⟨fun c => ?_, ?_⟩
    · have := stdSimplex.zero_le y a
      have := stdSimplex.zero_le y c
      dsimp only
      split_ifs <;> positivity
    · have h : y 0 + y 1 + y 2 + y 3 = 1 :=
        (Fin.sum_univ_four (y : Fin 4 → ℝ)).symm.trans y.2.2
      rw [Fin.sum_univ_four]
      fin_cases a <;> simp <;> linarith⟩

/-- The coordinates of a point of a cone in the tetrahedron. -/
theorem centreConePoint_apply (a : Fin 4) (y : stdSimplex ℝ (Fin 4)) (c : Fin 4) :
    centreConePoint a y c = if c = a then y a / 4 else y c + y a / 4 :=
  rfl

/-- The point of the cone over the face `a` that is a point whose coordinate `a` is least. -/
def conePoint (a : Fin 4) (x : stdSimplex ℝ (Fin 4)) (ha : ∀ c, x a ≤ x c) :
    stdSimplex ℝ (Fin 4) :=
  ⟨fun c => if c = a then 4 * x a else x c - x a, by
    refine ⟨fun c => ?_, ?_⟩
    · have := stdSimplex.zero_le x a
      dsimp only
      split_ifs
      · positivity
      · exact sub_nonneg.2 (ha c)
    · have h : x 0 + x 1 + x 2 + x 3 = 1 :=
        (Fin.sum_univ_four (x : Fin 4 → ℝ)).symm.trans x.2.2
      rw [Fin.sum_univ_four]
      fin_cases a <;> simp <;> linarith⟩

/-- The coordinates of a point of the tetrahedron in a cone. -/
theorem conePoint_apply (a : Fin 4) (x : stdSimplex ℝ (Fin 4)) (ha : ∀ c, x a ≤ x c) (c : Fin 4) :
    conePoint a x ha c = if c = a then 4 * x a else x c - x a :=
  rfl

/-- The map from the cones to the tetrahedron, before passing to the quotient. -/
def toOne : (Σ _ : τ ⊕ Fin 4, stdSimplex ℝ (Fin 4)) → (tetrahedron.assemble C).space
  | ⟨.inl t, y⟩ => Quot.mk _ ⟨.inl t, y⟩
  | ⟨.inr a, y⟩ => Quot.mk _ ⟨.inr 0, centreConePoint a y⟩

/-- The map from the tetrahedron to the cones, before passing to the quotient. -/
def toCone : (Σ _ : τ ⊕ Fin 1, stdSimplex ℝ (Fin 4)) → (coneTetrahedra.assemble C).space
  | ⟨.inl t, x⟩ => Quot.mk _ ⟨.inl t, x⟩
  | ⟨.inr _, x⟩ => Quot.mk _ ⟨.inr (Finite.exists_min fun c => x c).choose,
      conePoint _ x (Finite.exists_min fun c => x c).choose_spec⟩

/-- The image in the cones does not depend on the least coordinate that is chosen. -/
theorem toCone_eq (s : Fin 1) (x : stdSimplex ℝ (Fin 4)) (a : Fin 4) (ha : ∀ c, x a ≤ x c) :
    toCone C ⟨.inr s, x⟩ = Quot.mk _ ⟨.inr a, conePoint a x ha⟩ := by
  show Quot.mk _ _ = _
  generalize_proofs hb hb'
  generalize hb.choose = b at hb' ⊢
  rcases eq_or_ne b a with rfl | hba
  · rfl
  have h : x b = x a := le_antisymm (hb' a) (ha b)
  have key : ∀ b a : Fin 4, b ≠ a → coneTetrahedra.partner (.inl (b, a)) = .inl (a, b) ∧
      coneTetrahedra.map (.inl (b, a)) = swap b a := by decide +kernel
  obtain ⟨h1, h2⟩ := coneTetrahedra.assemble_inner C (key b a hba).1
  refine (mk_eq_mk_partner _ ((.inr b, a) : (τ ⊕ Fin 4) × Fin 4) (conePoint b x hb')
    (by simp [conePoint_apply, hba.symm, h])).trans ?_
  rw [h1, h2, (key b a hba).2]
  refine congrArg (fun y => Quot.mk _ (Sigma.mk _ y)) ?_
  ext c
  simp only [relabelPoint_apply, conePoint_apply, swap_inv]
  rcases eq_or_ne c a with rfl | hca
  · simp [h]
  rcases eq_or_ne c b with rfl | hcb
  · simp [h, hba, hba.symm]
  simp [swap_apply_of_ne_of_ne, hca, hcb, h]

/-- A tetrahedron and the cones over its faces have homeomorphic glued spaces, by the affine map
on each cone. -/
theorem exists_homeomorph_toOne [Finite τ] :
    ∃ φ : (coneTetrahedra.assemble C).space ≃ₜ (tetrahedron.assemble C).space,
      ∀ p, φ (Quot.mk _ p) = toOne C p := by
  have hcone : ∀ b : Fin 4, coneTetrahedra.portFace b = (b, b) := coneTetrahedra_portFace
  have hone : ∀ b : Fin 4, tetrahedron.portFace b = (0, b) := by decide +kernel
  have hmap : ∀ b : Fin 4, coneTetrahedra.map (.inr b) = swap b 3 ∧
      tetrahedron.map (.inr b) = swap b 3 := by decide +kernel
  have hf : ∀ p q, (coneTetrahedra.assemble C).Glued p q → toOne C p = toOne C q := by
    intro p q h
    refine apply_eq_of_ports C (toOne C) ?_ (fun i g hi x hx => ?_) h
    · rintro (f | b) x hx
      · rfl
      simp only [embed, hcone, hone, (hmap b).1, (hmap b).2, toOne]
      refine congrArg (fun y => Quot.mk _ (Sigma.mk _ y)) ?_
      have hb : x (swap b 3 b) = 0 := by rw [swap_apply_left]; exact hx
      ext c
      simp only [centreConePoint_apply, relabelPoint_apply, swap_inv, hb, zero_div, add_zero]
      split_ifs with hcb
      · rw [hcb, hb]
      · rfl
    · obtain ⟨a, c⟩ := i
      have key : ∀ (a c : Fin 4) g, coneTetrahedra.partner (.inl (a, c)) = .inl g →
          c ≠ a ∧ g = (c, a) ∧ coneTetrahedra.map (.inl (a, c)) = swap a c := by decide +kernel
      obtain ⟨hca, rfl, hm⟩ := key a c g hi
      rw [hm]
      refine congrArg (fun y => Quot.mk _ (Sigma.mk _ y)) ?_
      ext d
      simp only [centreConePoint_apply, relabelPoint_apply, swap_inv, swap_apply_right]
      dsimp only at hx
      rcases eq_or_ne d a with rfl | hda
      · simp [hca.symm, hx]
      rcases eq_or_ne d c with rfl | hdc
      · simp [hda, hx]
      simp [hda, hdc, swap_apply_of_ne_of_ne]
  have hg : ∀ p q, (tetrahedron.assemble C).Glued p q → toCone C p = toCone C q := by
    intro p q h
    refine apply_eq_of_ports C (toCone C) ?_ (fun i g hi => ?_) h
    · rintro (f | b) x hx
      · rfl
      have hb : x (swap b 3 b) = 0 := by rw [swap_apply_left]; exact hx
      simp only [embed, hcone, hone, (hmap b).1, (hmap b).2]
      rw [toCone_eq C 0 _ b fun c => by
        simp only [relabelPoint_apply, swap_inv, hb]; exact stdSimplex.zero_le _ _]
      refine congrArg (fun y => Quot.mk _ (Sigma.mk _ y)) ?_
      ext c
      simp only [conePoint_apply, relabelPoint_apply, swap_inv, hb, mul_zero, sub_zero]
      split_ifs with hcb
      · rw [hcb, hb]
      · rfl
    · exact absurd hi (by
        have : ∀ i g, tetrahedron.partner (.inl i) ≠ .inl g := fun _ _ => Sum.inr_ne_inl
        exact this i g)
  let f : (coneTetrahedra.assemble C).space → (tetrahedron.assemble C).space :=
    Quot.lift (toOne C) hf
  let g : (tetrahedron.assemble C).space → (coneTetrahedra.assemble C).space :=
    Quot.lift (toCone C) hg
  have hfg : ∀ z, f (g z) = z := by
    refine Quot.ind ?_
    rintro ⟨t | s, x⟩
    · rfl
    obtain ⟨a, ha⟩ := Finite.exists_min fun c => x c
    show f (toCone C ⟨.inr s, x⟩) = _
    rw [toCone_eq C s x a ha, Subsingleton.elim s 0]
    refine congrArg (fun y => Quot.mk _ (Sigma.mk _ y)) ?_
    ext c
    simp only [centreConePoint_apply, conePoint_apply, if_true]
    split_ifs with h
    · rw [h]; ring
    · ring
  have hgf : ∀ z, g (f z) = z := by
    refine Quot.ind ?_
    rintro ⟨t | a, y⟩
    · rfl
    have ha : ∀ c, centreConePoint a y a ≤ centreConePoint a y c := fun c => by
      simp only [centreConePoint_apply, if_true]
      split_ifs <;> linarith [stdSimplex.zero_le y c]
    show toCone C ⟨.inr 0, centreConePoint a y⟩ = _
    rw [toCone_eq C 0 _ a ha]
    refine congrArg (fun y => Quot.mk _ (Sigma.mk _ y)) ?_
    ext c
    simp only [centreConePoint_apply, conePoint_apply, if_true]
    split_ifs with h
    · rw [h]; ring
    · ring
  have hfc : Continuous f := by
    refine continuous_quot_lift _ (continuous_sigma ?_)
    rintro (t | a)
    · exact continuous_quot_mk.comp
        (continuous_sigmaMk (σ := fun _ : τ ⊕ Fin 1 => stdSimplex ℝ (Fin 4)) (i := .inl t))
    · refine continuous_quot_mk.comp ((continuous_sigmaMk
        (σ := fun _ : τ ⊕ Fin 1 => stdSimplex ℝ (Fin 4)) (i := .inr 0)).comp ?_)
      have hc : ∀ c : Fin 4, Continuous fun y : stdSimplex ℝ (Fin 4) => (y c) := fun c =>
        (continuous_apply c).comp continuous_subtype_val
      refine (continuous_pi fun c => ?_ : Continuous fun (y : stdSimplex ℝ (Fin 4)) (c : Fin 4) =>
        if c = a then y a / 4 else y c + y a / 4).subtype_mk _
      split_ifs
      · exact (hc a).div_const 4
      · exact (hc c).add ((hc a).div_const 4)
  have := (coneTetrahedra.assemble C).compactSpace_space
  have := (tetrahedron.assemble C).t2Space_space
  exact ⟨hfc.homeoOfEquivCompactToT2 (f := ⟨f, g, hgf, hfg⟩), fun _ => rfl⟩

/-- A 1–4 move keeps the cut space. -/
theorem nonempty_homeomorph_cut_cone [Finite τ] (S : Set (tetrahedron.assemble C).EndPair) :
    Nonempty ({z : (tetrahedron.assemble C).space //
        (tetrahedron.assemble C).rootHeight S z ≤ 2 / 3} ≃ₜ
      {z : (coneTetrahedra.assemble C).space //
        (coneTetrahedra.assemble C).rootHeight (coneReplacement.oldClass C '' S) z ≤ 2 / 3}) := by
  obtain ⟨φ, hφ⟩ := exists_homeomorph_toOne C
  have hinj := coneReplacement.oldClass_injective C rfl
  have hl : ∀ t a, (coneTetrahedra.assemble C).AtRoot (coneReplacement.oldClass C '' S) (.inl t) a ↔
      (tetrahedron.assemble C).AtRoot S (.inl t) a := fun t a =>
    hinj.mem_set_image (a := (tetrahedron.assemble C).cornerClass (.inl t, a))
  have hr : ∀ a c : Fin 4,
      (coneTetrahedra.assemble C).AtRoot (coneReplacement.oldClass C '' S) (.inr a) c ↔
        c ≠ a ∧ (tetrahedron.assemble C).AtRoot S (.inr 0) c := by
    intro a c
    have hcentre : ∀ a : Fin 4, coneTetrahedra.InnerNear 4 (a, a, a) (0, 0, 0) := by decide +kernel
    have hold : ∀ a c : Fin 4, c ≠ a →
        coneTetrahedra.InnerNear 4 (coneReplacement.fwd (0, c, c)) (a, c, c) := by decide +kernel
    rcases eq_or_ne c a with rfl | hca
    · refine iff_of_false (fun ⟨r, _, hr⟩ => ?_) fun h => h.1 rfl
      exact coneReplacement.transfer_inr_ne_inl C none r
        (((hcentre c).innerPair_eq C).symm.trans hr.symm)
    · show _ ∈ _ '' _ ↔ _
      rw [show (coneTetrahedra.assemble C).cornerClass (.inr a, c) =
        coneReplacement.oldClass C ((tetrahedron.assemble C).cornerClass (.inr 0, c)) from
          ((hold a c hca).innerPair_eq C).symm]
      exact hinj.mem_set_image.trans (and_iff_right hca).symm
  refine nonempty_homeomorph_cut φ (isConicalHeight_comp φ.continuous
    (fun t a x => Sum.elim (fun _ => 1 - x a)
      (fun b => if a = b then 1 - x a else 1 - x a - x b / 4) t)
    (fun t a r x hr' => ?_) (fun t a x ha hx => ?_) fun t x => ?_)
  · rcases t with t | b
    · exact one_sub_coneScale a r x
    · rcases eq_or_ne a b with rfl | hab
      · simp [one_sub_coneScale]
      · simp only [Sum.elim_inr, if_neg hab, coneScale_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hab.symm]
        ring
  · rcases t with t | b
    · refine ⟨?_, _, a, x, hφ _, (hl t a).1 ha, by simp⟩
      have := stdSimplex.le_one x a
      constructor <;> simp <;> linarith
    · obtain ⟨hab, ha'⟩ := (hr b a).1 ha
      refine ⟨?_, _, a, centreConePoint b x, hφ _, ha', ?_⟩
      · have := add_le_one x hab
        have := stdSimplex.zero_le x b
        simp only [Sum.elim_inr, if_neg hab]
        constructor <;> linarith
      · simp only [Sum.elim_inr, centreConePoint_apply, if_neg hab]
        ring
  · rcases t with t | b
    · exact ⟨_, x, hφ _, fun a ha h => ⟨a, (hl t a).2 ha, by linarith⟩⟩
    · refine ⟨_, centreConePoint b x, hφ _, fun a ha h => ?_⟩
      rw [centreConePoint_apply] at h
      split_ifs at h with hab
      · linarith [stdSimplex.le_one x b]
      · exact ⟨a, (hr b a).2 ⟨hab, ha⟩, by linarith [add_le_one x hab]⟩

end Cone

/-- A 2–3 move keeps the cut space. -/
theorem nonempty_homeomorph_cut_move {τ : Type} (C : Context τ (Fin 2 × Fin 3))
    (S : Set (twoBipyramid.assemble C).EndPair) :
    Nonempty ({z : (twoBipyramid.assemble C).space //
        (twoBipyramid.assemble C).rootHeight S z ≤ 2 / 3} ≃ₜ
      {z : (threeBipyramid.assemble C).space //
        (threeBipyramid.assemble C).rootHeight (bipyramidReplacement.oldClass C '' S) z ≤
          2 / 3}) := by
  obtain ⟨φ, hφ, -⟩ := (isMove23_bipyramid C).exists_homeomorph_toTwo
  have hinj := bipyramidReplacement.oldClass_injective C rfl
  set S' := bipyramidReplacement.oldClass C '' S
  have hl : ∀ t a, (threeBipyramid.assemble C).AtRoot S' (.inl t) a ↔
      (twoBipyramid.assemble C).AtRoot S (.inl t) a := fun t a =>
    hinj.mem_set_image (a := (twoBipyramid.assemble C).cornerClass (.inl t, a))
  -- the corners of the two tetrahedra that the corners of the three are
  have hrim : ∀ (i : Fin 2) (k : Fin 3) (a : Fin 4), a ≠ 3 → a ≠ k.castSucc →
      ((threeBipyramid.assemble C).AtRoot S' (.inr k) a ↔
        (twoBipyramid.assemble C).AtRoot S (.inr i) a) := fun i k a h h' => by
    have key : ∀ (i : Fin 2) (k : Fin 3) (a : Fin 4), a ≠ 3 → a ≠ k.castSucc →
        threeBipyramid.InnerNear 3 (bipyramidReplacement.fwd (i, a, a)) (k, a, a) := by
      decide +kernel
    show _ ∈ _ '' _ ↔ _
    rw [show (threeBipyramid.assemble C).cornerClass (.inr k, a) =
      bipyramidReplacement.oldClass C ((twoBipyramid.assemble C).cornerClass (.inr i, a)) from
        ((key i k a h h').innerPair_eq C).symm]
    exact hinj.mem_set_image
  have hend : ∀ k : Fin 3, ((threeBipyramid.assemble C).AtRoot S' (.inr k) 3 ↔
        (twoBipyramid.assemble C).AtRoot S (.inr 0) 3) ∧
      ((threeBipyramid.assemble C).AtRoot S' (.inr k) k.castSucc ↔
        (twoBipyramid.assemble C).AtRoot S (.inr 1) 3) := fun k => by
    have key : ∀ k : Fin 3, threeBipyramid.InnerNear 3 (bipyramidReplacement.fwd (0, 3, 3))
        (k, 3, 3) ∧ threeBipyramid.InnerNear 3 (bipyramidReplacement.fwd (1, 3, 3))
        (k, k.castSucc, k.castSucc) := by decide +kernel
    constructor
    · show _ ∈ _ '' _ ↔ _
      rw [show (threeBipyramid.assemble C).cornerClass (.inr k, 3) =
        bipyramidReplacement.oldClass C ((twoBipyramid.assemble C).cornerClass (.inr 0, 3)) from
          ((key k).1.innerPair_eq C).symm]
      exact hinj.mem_set_image
    · show _ ∈ _ '' _ ↔ _
      rw [show (threeBipyramid.assemble C).cornerClass (.inr k, k.castSucc) =
        bipyramidReplacement.oldClass C ((twoBipyramid.assemble C).cornerClass (.inr 1, 3)) from
          ((key k).2.innerPair_eq C).symm]
      exact hinj.mem_set_image
  have hside : ∀ k (x : stdSimplex ℝ (Fin 4)), ∃ i : Fin 2,
      φ (Quot.mk _ ⟨.inr k, x⟩) = Quot.mk _ ⟨.inr i, Bipyramidal.oldPoint k x⟩ ∧
        (i = 0 ↔ x k.castSucc ≤ x 3) := fun k x => by
    rw [hφ]
    by_cases h : x k.castSucc ≤ x 3
    · exact ⟨0, if_pos h, iff_of_true rfl h⟩
    · exact ⟨1, if_neg h, iff_of_false (by decide) h⟩
  refine nonempty_homeomorph_cut φ (isConicalHeight_comp φ.continuous
    (fun t a x => Sum.elim (fun _ => 1 - x a) (fun k : Fin 3 =>
      if a = 3 then 1 - x 3 + x k.castSucc
      else if a = k.castSucc then 1 - x k.castSucc + x 3
      else 1 - x a - 2 / 3 * min (x 3) (x k.castSucc)) t)
    (fun t a r x hr => ?_) (fun t a x ha hx => ?_) fun t x => ?_)
  · rcases t with t | k
    · exact one_sub_coneScale a r x
    simp only [Sum.elim_inr]
    rcases eq_or_ne a 3 with rfl | ha3
    · rw [if_pos rfl, if_pos rfl, one_sub_coneScale, coneScale_apply,
        Pi.single_eq_of_ne (castSucc_ne_three k)]
      ring
    rcases eq_or_ne a k.castSucc with rfl | hak
    · rw [if_neg ha3, if_neg ha3, if_pos rfl, if_pos rfl, one_sub_coneScale, coneScale_apply,
        Pi.single_eq_of_ne ha3.symm]
      ring
    · rw [if_neg ha3, if_neg ha3, if_neg hak, if_neg hak, one_sub_coneScale, coneScale_apply,
        coneScale_apply, Pi.single_eq_of_ne ha3.symm, Pi.single_eq_of_ne hak.symm, mul_zero,
        add_zero, add_zero, ← mul_min_of_nonneg _ _ hr]
      ring
  · rcases t with t | k
    · refine ⟨?_, _, a, x, hφ _, (hl t a).1 ha, rfl⟩
      have := stdSimplex.le_one x a
      constructor <;> simp <;> linarith
    obtain ⟨i, hi, hi0⟩ := hside k x
    simp only [Sum.elim_inr]
    rcases eq_or_ne a 3 with rfl | ha3
    · have h := add_le_one x (castSucc_ne_three k)
      obtain rfl : i = 0 := hi0.2 (by linarith)
      have := stdSimplex.zero_le x k.castSucc
      refine ⟨?_, _, 3, _, hi, (hend k).1.1 ha, ?_⟩
      · rw [if_pos rfl]
        constructor <;> linarith
      · simp only [if_pos, Bipyramidal.oldPoint_apply,
          abs_of_nonneg (sub_nonneg.2 (hi0.1 rfl))]
        ring
    rcases eq_or_ne a k.castSucc with rfl | hak
    · have h := add_le_one x ha3
      have hlt : x 3 < x k.castSucc := by linarith
      obtain rfl : i = 1 := (Fin.eq_zero_or_eq_succ i).elim
        (fun h0 => absurd (hi0.1 h0) (not_le.2 hlt)) fun ⟨j, hj⟩ => by
          rw [hj, Subsingleton.elim j 0]; rfl
      have := stdSimplex.zero_le x 3
      refine ⟨?_, _, 3, _, hi, (hend k).2.1 ha, ?_⟩
      · rw [if_neg ha3, if_pos rfl]
        constructor <;> linarith
      · simp only [if_neg ha3, if_pos, Bipyramidal.oldPoint_apply,
          abs_of_nonpos (sub_nonpos.2 hlt.le)]
        ring
    · have h := add_add_le_one x ha3 hak (castSucc_ne_three k).symm
      have h3 := min_le_left (x 3) (x k.castSucc)
      have hk := min_le_right (x 3) (x k.castSucc)
      have h0 : 0 ≤ min (x 3) (x k.castSucc) :=
        le_min (stdSimplex.zero_le x 3) (stdSimplex.zero_le x _)
      refine ⟨?_, _, a, _, hi, (hrim i k a ha3 hak).1 ha, ?_⟩
      · rw [if_neg ha3, if_neg hak]
        constructor <;> linarith
      · simp only [if_neg ha3, if_neg hak, Bipyramidal.oldPoint_apply]
        ring
  · rcases t with t | k
    · exact ⟨_, x, hφ _, fun a ha h => ⟨a, (hl t a).2 ha, by linarith⟩⟩
    obtain ⟨i, hi, hi0⟩ := hside k x
    refine ⟨_, _, hi, fun a ha h => ?_⟩
    simp only [Bipyramidal.oldPoint_apply] at h
    have h3 := min_le_left (x 3) (x k.castSucc)
    have hk := min_le_right (x 3) (x k.castSucc)
    rcases eq_or_ne a 3 with rfl | ha3
    · rw [if_pos rfl] at h
      by_cases hc : x k.castSucc ≤ x 3
      · obtain rfl := hi0.2 hc
        rw [abs_of_nonneg (sub_nonneg.2 hc)] at h
        exact ⟨3, (hend k).1.2 ha, by linarith [stdSimplex.zero_le x k.castSucc]⟩
      · obtain rfl : i = 1 := (Fin.eq_zero_or_eq_succ i).elim
          (fun h0 => absurd (hi0.1 h0) hc) fun ⟨j, hj⟩ => by
            rw [hj, Subsingleton.elim j 0]; rfl
        rw [abs_of_nonpos (sub_nonpos.2 (not_le.1 hc).le)] at h
        exact ⟨k.castSucc, (hend k).2.2 ha, by linarith [stdSimplex.zero_le x 3]⟩
    rw [if_neg ha3] at h
    split_ifs at h with hak
    · linarith [stdSimplex.le_one x 3]
    · exact ⟨a, (hrim i k a ha3 hak).2 ha,
        by linarith [add_add_le_one x ha3 hak (castSucc_ne_three k).symm]⟩

/-- A relabelling keeps the cut space. -/
theorem nonempty_homeomorph_cut_relabel (K : TetrahedralGluing σ) (S : Set K.EndPair) (e : σ ≃ σ')
    (π : σ → Perm (Fin 4)) :
    Nonempty ({z : K.space // K.rootHeight S z ≤ 2 / 3} ≃ₜ
      {z : (K.relabel e π).space //
        (K.relabel e π).rootHeight (K.relabelEndPair e π '' S) z ≤ 2 / 3}) := by
  obtain ⟨φ, hφ, -⟩ := exists_homeomorph_of_relabel (K := K) (L := K.relabel e π) (e := e) (π := π)
    fun f => by simp [relabel]
  have hroot : ∀ t a, (K.relabel e π).AtRoot (K.relabelEndPair e π '' S) (e t) (π t a) ↔
      K.AtRoot S t a := fun t a =>
    (K.relabelEndPair e π).injective.mem_set_image (a := K.cornerClass (t, a))
  refine Nonempty.map Homeomorph.symm (nonempty_homeomorph_cut φ (isConicalHeight_comp φ.continuous
    (fun _ a x => 1 - x a) (fun _ a r x _ => one_sub_coneScale a r x) (fun t a x ha hx => ?_)
    fun t x => ?_))
  · refine ⟨?_, _, π t a, _, hφ _, (hroot t a).2 ha, by simp⟩
    have := stdSimplex.le_one x a
    constructor <;> linarith
  · refine ⟨_, _, hφ _, fun a ha h => ?_⟩
    obtain ⟨a, rfl⟩ := (π t).surjective a
    exact ⟨a, (hroot t a).1 ha, by simp at h; linarith⟩

/-- Rooted gluings joined by moves have homeomorphic cut spaces. -/
theorem RootedEquivalent.nonempty_homeomorph_cut {X Y : Rooted} (h : RootedEquivalent X Y)
    (hX : X.2.1.IsRooted X.2.2) :
    Nonempty ({z : X.2.1.space // X.2.1.rootHeight X.2.2 z ≤ 2 / 3} ≃ₜ
      {z : Y.2.1.space // Y.2.1.rootHeight Y.2.2 z ≤ 2 / 3}) := by
  induction h with
  | rel X Y h =>
    cases h with
    | relabel K S e π => exact nonempty_homeomorph_cut_relabel K S e π
    | move C S => exact nonempty_homeomorph_cut_move C S
    | @cone τ _ C S =>
      have : Finite (τ ⊕ Fin 1) := hX.finite
      have : Finite τ := Finite.of_injective _ (Sum.inl_injective (β := Fin 1))
      exact nonempty_homeomorph_cut_cone C S
  | refl X => exact ⟨Homeomorph.refl _⟩
  | symm X Y h ih =>
    exact (ih ((RootedEquivalent.isRooted_iff h).2 hX)).map Homeomorph.symm
  | trans X Y Z h h' ih ih' =>
    obtain ⟨e⟩ := ih hX
    obtain ⟨e'⟩ := ih' ((RootedEquivalent.isRooted_iff h).1 hX)
    exact ⟨e.trans e'⟩

end TetrahedralGluing
