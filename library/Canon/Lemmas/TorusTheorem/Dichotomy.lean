/-
A normal cyclic subgroup or a nested family, from a plane system.
-/
import Canon.Lemmas.TorusTheorem.Component
import Canon.Lemmas.TorusTheorem.Line

/-!
# The algebraic core of the torus theorem

A free abelian subgroup of rank two that fixes no boundary plane has a cut. If some translates of
the cut cross, either they form one component, and then an element of infinite order generating a
normal subgroup fixes all boundary planes, or the branches of the components form a nested
family. If none cross, the translates form one. In both families the stabiliser of a member
carries some element of infinite order to itself or its inverse.

Route: Scott-Swarup, regular neighbourhoods of almost invariant sets, for one orbit of planes.
-/

open Set
open scoped Pointwise

namespace TorusTheorem

variable {G W : Type*} [Group G] [MulAction G W] {A : Subgroup G} {Z : Set W}

/-- A group fixing a plane of finitely many translates under the stabiliser of a point lies in
that stabiliser. -/
theorem IsPlane.le_stabilizer_of_finite_orbit (hS : IsPlaneSystem G W) (h : IsPlane A Z) (w : W)
    (hfin : {E | ∃ g ∈ MulAction.stabilizer G w, g • Z = E}.Finite) :
    A ≤ MulAction.stabilizer G w := by
  obtain ⟨e⟩ := hS.stabilizer_equiv w
  obtain ⟨Fw⟩ := nonempty_frame e
  have hZw : (MulAction.stabilizer G Z).relIndex (MulAction.stabilizer G w) ≠ 0 := by
    have hrange : (MulAction.orbit (MulAction.stabilizer G w) Z).Finite :=
      hfin.subset fun E ⟨g, hg⟩ => ⟨g.1, g.2, hg⟩
    have heq : (MulAction.stabilizer G Z).subgroupOf (MulAction.stabilizer G w) =
        MulAction.stabilizer (MulAction.stabilizer G w) Z := rfl
    rw [Subgroup.relIndex, heq, MulAction.index_stabilizer]
    exact ((Set.ncard_pos hrange).2 ⟨Z, MulAction.mem_orbit_self Z⟩).ne'
  have hAw : (MulAction.stabilizer G w ⊓ A).relIndex (MulAction.stabilizer G w) ≠ 0 := by
    rw [Subgroup.inf_relIndex_left]
    exact Subgroup.relIndex_ne_zero_trans h.relIndex_stabilizer_ne_zero hZw
  obtain ⟨S, hSle, ⟨FS⟩, hSi⟩ := Fw.exists_common hAw
  obtain ⟨eS⟩ := FS.nonempty_mulEquiv
  obtain ⟨F⟩ := h.frame
  intro a ha
  exact (hS.smul_mem_iff S eS {w} ((isCut_singleton w).of_relIndex_ne_zero
    (hSle.trans inf_le_left) hSi) a (fun s hs => (F.commute ha (hSle hs).2).eq) w).2 rfl

/-- The powers of the second axis of a frame with its ends on both sides of a plane move every
set lying on one side of that plane. -/
theorem Frame.smul_ne_of_endIn {F : Frame A} {D β : Set W} (h₁ : F.EndIn D)
    (h₂ : F.flip.EndIn Dᶜ) {x : W} (hx : x ∈ β) (hβ : ∀ y ∈ β, x ∈ D ↔ y ∈ D) {n : ℤ}
    (hn : n ≠ 0) : F.b ^ n • β ≠ β := by
  intro hfix
  have hpow : ∀ k : ℤ, F.elt 0 (n * k) • x ∈ β := fun k => by
    have : F.elt 0 (n * k) ∈ MulAction.stabilizer G β := by
      rw [← F.b_zpow, zpow_mul]
      exact Subgroup.zpow_mem _ hfix k
    rw [← MulAction.mem_stabilizer_iff.1 this]
    exact smul_mem_smul_set hx
  obtain ⟨N₁, hN₁⟩ := h₁ x
  obtain ⟨N₂, hN₂⟩ := h₂ x
  have hnn : (1 : ℤ) ≤ n * n := by nlinarith [mul_self_pos.2 hn]
  have hup := hN₁ 0 (n * (n * |N₁|)) (by nlinarith [le_abs_self N₁, abs_nonneg N₁])
  have hdown := hN₂ 0 (-(n * (-(n * |N₂|)))) (by nlinarith [le_abs_self N₂, abs_nonneg N₂])
  rw [Frame.flip_elt, neg_neg] at hdown
  exact hdown ((hβ _ (hpow _)).1 ((hβ _ (hpow _)).2 hup))

/-- A branch at the component of a crossing plane is carried to a branch disjoint from it by an
element fixing the component. -/
theorem exists_smul_branch (hS : IsPlaneSystem G W) (h : IsPlane A Z) {P : Set W}
    (hP : P ∈ sides G Z) (hX : ∃ Q ∈ sides G Z, Crosses P Q) (w : W) :
    ∃ b : G, b • branch (component G Z P) w ≠ branch (component G Z P) w ∧
      b • branch (component G Z P) w ≠ (branch (component G Z P) w)ᶜ ∧
      Disjoint (b • branch (component G Z P) w) (branch (component G Z P) w) := by
  obtain ⟨Q, hQ, hPQ⟩ := hX
  obtain ⟨B, hB⟩ := exists_isPlane h hP
  obtain ⟨C, hC⟩ := exists_isPlane h hQ
  obtain ⟨F, -, -, -, -, h₁, h₂⟩ := hB.exists_frame_of_crosses hS hC hPQ
  have hne : ∀ n : ℤ, n ≠ 0 →
      F.b ^ n • branch (component G Z P) w ≠ branch (component G Z P) w := fun n hn =>
    F.smul_ne_of_endIn h₁ h₂ (self_mem_branch _ w)
      (fun y hy => hy Q (Relation.ReflTransGen.single ⟨hQ, hPQ⟩)) hn
  have hb1 : F.b • branch (component G Z P) w ≠ branch (component G Z P) w := by
    simpa using hne 1 one_ne_zero
  refine ⟨F.b, hb1, fun e => hne 2 two_ne_zero ?_, ?_⟩
  · rw [show F.b ^ (2 : ℤ) = F.b * F.b from zpow_two _, mul_smul, e, smul_set_compl, e,
      compl_compl]
  · rw [smul_branch_component, hB.isCut.smul_eq F.b_mem] at hb1 ⊢
    exact (branch_eq_or_disjoint _ w (F.b • w)).resolve_left hb1

/-- An element normalising the stabiliser of a crossing pair. -/
theorem stabilizer_inf_map (g : G) {P Q : Set W} :
    (MulAction.stabilizer G P ⊓ MulAction.stabilizer G Q).map (MulAut.conj g).toMonoidHom =
      MulAction.stabilizer G (g • P) ⊓ MulAction.stabilizer G (g • Q) := by
  rw [Subgroup.map_inf _ _ _ (MulAut.conj g).injective,
    MulAction.stabilizer_smul_eq_stabilizer_map_conj,
    MulAction.stabilizer_smul_eq_stabilizer_map_conj]

/-- The crossing case. -/
theorem exists_normal_or_nestedFamily_of_crosses (hS : IsPlaneSystem G W) (h : IsPlane A Z)
    {P Q : Set W} (hP : P ∈ sides G Z) (hQ : Q ∈ sides G Z) (hPQ : Crosses P Q) :
    (∃ c : G, ¬ IsOfFinOrder c ∧ (Subgroup.zpowers c).Normal ∧ ∀ w : W, c • w = w) ∨
    ∃ F : Set (Set W), IsNestedFamily G F ∧ F.Nonempty ∧
      (∀ E ∈ F, ∃ g : G, g • E ≠ E ∧ g • E ≠ Eᶜ) ∧
      (∀ s ⊆ F, (∀ E ∈ F, E ∈ s ↔ Eᶜ ∉ s) → (∀ E ∈ s, ∀ E' ∈ F, E ⊆ E' → E' ∈ s) →
        (∀ g : G, ∀ E ∈ s, g • E ∈ s) → (∀ w, {E ∈ s | w ∉ E}.Finite) → False) ∧
      ∀ E ∈ F, ∃ c : G, ¬ IsOfFinOrder c ∧
        ∀ g : G, g • E = E → g * c * g⁻¹ = c ∨ g * c * g⁻¹ = c⁻¹ := by
  have hX : ∀ g : G, ∃ R ∈ sides G Z, Crosses (g • P) R := fun g =>
    ⟨g • Q, smul_mem_sides hQ g, hPQ.smul g⟩
  have hP' := fun g : G => smul_mem_sides hP g
  -- the stabiliser of a crossing pair of a component is carried by those fixing the component
  have haxis : ∀ g : G, ∃ c : G, ¬ IsOfFinOrder c ∧
      c ∈ MulAction.stabilizer G (g • P) ⊓ MulAction.stabilizer G (g • Q) ∧
      ∀ a : G, component G Z (a • g • P) = component G Z (g • P) →
        a * c * a⁻¹ = c ∨ a * c * a⁻¹ = c⁻¹ := by
    intro g
    obtain ⟨B, hB⟩ := exists_isPlane h (hP' g)
    obtain ⟨C, hC⟩ := exists_isPlane h (smul_mem_sides hQ g)
    obtain ⟨c, hc, hcm, hconj⟩ := hB.exists_conj_eq_or_eq_inv hS hC (hPQ.smul g)
    refine ⟨c, hc, hcm, fun a ha => hconj a ?_⟩
    rw [stabilizer_inf_map]
    exact stabilizer_inf_eq_of_mem_component hS h (hP' g) (smul_mem_sides hQ g) (hPQ.smul g)
      (ha ▸ Relation.ReflTransGen.refl) _ (smul_mem_sides (smul_mem_sides hQ g) a)
      ((hPQ.smul g).smul a)
  by_cases hone : ∀ g : G, component G Z (g • P) = component G Z P
  · obtain ⟨c, hc, -, hconj⟩ := haxis 1
    simp only [one_smul, hone, forall_const] at hconj
    have hn : (Subgroup.zpowers c).Normal := ⟨fun x hx g => by
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
      rw [← conj_zpow]
      rcases hconj g with e | e <;> rw [e]
      · exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers c) i
      · exact Subgroup.zpow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers c)) i⟩
    refine Or.inl ⟨c, hc, hn, fun w => ?_⟩
    obtain ⟨e⟩ := hS.stabilizer_equiv w
    obtain ⟨Fw⟩ := nonempty_frame e
    -- the squares centralise `c`
    have hsq : ∀ g : G, g * g ∈ Subgroup.centralizer {c} := fun g => by
      rw [Subgroup.mem_centralizer_singleton_iff, ← mul_inv_eq_iff_eq_mul, mul_inv_rev,
        show g * g * c * (g⁻¹ * g⁻¹) = g * (g * c * g⁻¹) * g⁻¹ by group]
      rcases hconj g with e' | e' <;> rw [e']
      · exact e'
      · rw [← conj_inv, e', inv_inv]
    have hcen : (MulAction.stabilizer G w ⊓ Subgroup.centralizer {c}).relIndex
        (MulAction.stabilizer G w) ≠ 0 :=
      Fw.relIndex_ne_zero (m := 2) (i := 0) (j := 2) two_ne_zero
        ⟨Subgroup.zpow_mem _ Fw.a_mem 2, by rw [zpow_two]; exact hsq _⟩ two_ne_zero
        ⟨Fw.elt_mem 0 2, by rw [← Fw.b_zpow, zpow_two]; exact hsq _⟩
    obtain ⟨S, hSle, ⟨FS⟩, hSi⟩ := Fw.exists_common hcen
    obtain ⟨eS⟩ := FS.nonempty_mulEquiv
    exact (hS.smul_mem_iff S eS {w} ((isCut_singleton w).of_relIndex_ne_zero
      (hSle.trans inf_le_left) hSi) c
      (fun s hs => (Subgroup.mem_centralizer_singleton_iff.1 (hSle hs).2).symm) w).2 rfl
  push Not at hone
  obtain ⟨g₁, hg₁⟩ := hone
  obtain ⟨u₀⟩ : Nonempty W := ⟨h.nonempty.some⟩
  refine Or.inr ⟨branches G Z P, isNestedFamily_branches h hP ⟨Q, hQ, hPQ⟩,
    ⟨_, 1, u₀, .inl rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨g, w, rfl | rfl⟩ <;>
      obtain ⟨b, hb₁, hb₂, -⟩ := exists_smul_branch hS h (hP' g) (hX g) w
    · exact ⟨b, hb₁, hb₂⟩
    · refine ⟨b, ?_, ?_⟩ <;> rw [smul_set_compl]
      exacts [compl_injective.ne hb₁, fun e => hb₂ (by rw [← compl_inj_iff, e])]
  · intro s hsF hiff hup hinv hfin
    have hnot : ∀ (g : G) (w : W), branch (component G Z (g • P)) w ∉ s := by
      intro g w hmem
      obtain ⟨b, -, -, hdisj⟩ := exists_smul_branch hS h (hP' g) (hX g) w
      refine (hiff _ (hsF hmem)).1 hmem (hup _ (hinv b _ hmem) _
        ⟨g, w, .inr rfl⟩ hdisj.subset_compl_right)
    obtain ⟨u, u', hu⟩ := exists_branch_union_eq_univ hP (hP' g₁) ⟨Q, hQ, hPQ⟩ (hX g₁)
      (Ne.symm hg₁) u₀
    refine hnot g₁ u' (hup (branch (component G Z P) u)ᶜ ?_ _ ⟨g₁, u', .inl rfl⟩ fun x hx =>
      ((eq_univ_iff_forall.1 hu) x).resolve_left hx)
    rw [hiff _ ⟨1, u, .inr (by rw [one_smul])⟩, compl_compl]
    simpa using hnot 1 u
  · rintro E ⟨g, w, hE⟩
    obtain ⟨c, hc, -, hconj⟩ := haxis g
    refine ⟨c, hc, fun a ha => hconj a ?_⟩
    have hb : a • branch (component G Z (g • P)) w = branch (component G Z (g • P)) w := by
      rcases hE with rfl | rfl
      exacts [ha, compl_injective (by rw [← smul_set_compl, ha])]
    rw [smul_branch_component] at hb
    exact component_eq_of_branch_eq (smul_mem_sides (hP' g) a) (hP' g)
      (by simpa only [smul_smul] using hX (a * g)) (hX g) hb

/-- The case without crossings. -/
theorem exists_nestedFamily_of_forall_not_crosses (hS : IsPlaneSystem G W) (h : IsPlane A Z)
    (hA : ∀ w : W, ¬ A ≤ MulAction.stabilizer G w)
    (hX : ∀ P ∈ sides G Z, ∀ Q ∈ sides G Z, ¬ Crosses P Q) :
    ∃ F : Set (Set W), IsNestedFamily G F ∧ F.Nonempty ∧
      (∀ E ∈ F, ∃ g : G, g • E ≠ E ∧ g • E ≠ Eᶜ) ∧
      (∀ s ⊆ F, (∀ E ∈ F, E ∈ s ↔ Eᶜ ∉ s) → (∀ E ∈ s, ∀ E' ∈ F, E ⊆ E' → E' ∈ s) →
        (∀ g : G, ∀ E ∈ s, g • E ∈ s) → (∀ w, {E ∈ s | w ∉ E}.Finite) → False) ∧
      ∀ E ∈ F, ∃ c : G, ¬ IsOfFinOrder c ∧
        ∀ g : G, g • E = E → g * c * g⁻¹ = c ∨ g * c * g⁻¹ = c⁻¹ := by
  have hZ : Z ∈ sides G Z := ⟨1, .inl (one_smul G Z).symm⟩
  obtain ⟨u₀, hu₀⟩ := h.nonempty
  refine ⟨sides G Z, ⟨fun g E hE => smul_mem_sides hE g, fun E hE => compl_mem_sides hE,
    fun E hE => (exists_isPlane h hE).choose_spec.nonempty, fun E hE E' hE' => ?_,
    finite_sides_separating h.isCut⟩, ⟨Z, hZ⟩, ?_, ?_, ?_⟩
  · by_contra hh
    simp only [not_or, not_disjoint_iff, not_subset] at hh
    obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, ⟨c, hc, hc'⟩, h₄⟩ := hh
    exact hX E hE E' hE' ⟨⟨c, hc, hc'⟩, ⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, h₄⟩
  · intro E hE
    by_contra hall
    push Not at hall
    obtain ⟨g₀, hg₀⟩ := hE
    refine hA u₀ (h.le_stabilizer_of_finite_orbit hS u₀
      ((Set.toFinite ({Z, Zᶜ} : Set (Set W))).subset ?_))
    rintro _ ⟨g, -, rfl⟩
    have key := hall (g₀ * g * g₀⁻¹)
    by_cases e : g • Z = Z
    · exact .inl e
    refine .inr (MulAction.injective g₀ ?_)
    rcases hg₀ with rfl | rfl
    · simp only [mul_smul, inv_smul_smul, ← smul_set_compl] at key
      exact key fun e' => e (MulAction.injective g₀ e')
    · simp only [smul_set_compl, compl_compl, mul_smul, inv_smul_smul] at key ⊢
      rw [← key fun e' => e (MulAction.injective g₀ (compl_injective e')), compl_compl]
  · intro s _ hiff _ hinv hfin
    -- one of the two sides holds with all its translates
    have key : ∀ {P : Set W}, IsPlane A P → P ∈ s → False := by
      intro P hPl hPs
      obtain ⟨w, hw⟩ := (ne_univ_iff_exists_notMem P).1 hPl.ne_univ
      refine hA w (hPl.le_stabilizer_of_finite_orbit hS w ((hfin w).subset ?_))
      rintro _ ⟨g, hg, rfl⟩
      refine ⟨hinv g P hPs, fun e => hw ?_⟩
      rw [← MulAction.mem_stabilizer_iff.1 hg] at e
      exact smul_mem_smul_set_iff.1 e
    by_cases hs : Z ∈ s
    · exact key h hs
    · exact key h.compl (not_not.1 (mt (hiff Z hZ).2 hs))
  · intro E hE
    obtain ⟨B, hB⟩ := exists_isPlane h hE
    obtain ⟨F⟩ := hB.frame
    obtain ⟨c, hc, hconj⟩ := exists_conj_eq_or_eq_inv_of_relIndex hS.torsion_free F
      hB.le_stabilizer hB.relIndex_stabilizer_ne_zero
    exact ⟨c, hc, fun g hg => hconj g hg⟩

/-- **Algebraic core of the torus theorem.** A free abelian subgroup of rank two fixing no point
of a plane system gives either an element of infinite order that generates a normal subgroup and
fixes all points, or a nested family without invariant choice of sides in which each stabiliser
carries some element of infinite order to itself or its inverse. -/
theorem exists_normal_or_nestedFamily (hS : IsPlaneSystem G W) {A : Subgroup G}
    (e : A ≃* Multiplicative (ℤ × ℤ)) (hA : ∀ w : W, ¬ A ≤ MulAction.stabilizer G w) :
    (∃ c : G, ¬ IsOfFinOrder c ∧ (Subgroup.zpowers c).Normal ∧ ∀ w : W, c • w = w) ∨
    ∃ F : Set (Set W), IsNestedFamily G F ∧ F.Nonempty ∧
      (∀ E ∈ F, ∃ g : G, g • E ≠ E ∧ g • E ≠ Eᶜ) ∧
      (∀ s ⊆ F, (∀ E ∈ F, E ∈ s ↔ Eᶜ ∉ s) → (∀ E ∈ s, ∀ E' ∈ F, E ⊆ E' → E' ∈ s) →
        (∀ g : G, ∀ E ∈ s, g • E ∈ s) → (∀ w, {E ∈ s | w ∉ E}.Finite) → False) ∧
      ∀ E ∈ F, ∃ c : G, ¬ IsOfFinOrder c ∧
        ∀ g : G, g • E = E → g * c * g⁻¹ = c ∨ g * c * g⁻¹ = c⁻¹ := by
  obtain ⟨Z, hZ, hne, huniv⟩ := hS.exists_isCut A e
  have h : IsPlane A Z := ⟨nonempty_frame e, hZ, hne, huniv⟩
  by_cases hX : ∃ P ∈ sides G Z, ∃ Q ∈ sides G Z, Crosses P Q
  · obtain ⟨P, hP, Q, hQ, hPQ⟩ := hX
    exact exists_normal_or_nestedFamily_of_crosses hS h hP hQ hPQ
  · push Not at hX
    exact Or.inr (exists_nestedFamily_of_forall_not_crosses hS h hA hX)

end TorusTheorem
