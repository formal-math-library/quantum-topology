/-
Classes of degree one on spheres, and functions extended over further points.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.OffCochain
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.SphereClasses

/-!
# Degree one on spheres

A function of two points closed on a complex homeomorphic to the proper faces of a simplex is
exact if the simplex has dimension at least three; for a triangle these functions are multiples
of one.  A complex with a preconnected polyhedron is joined.  Over further points, no two in a
face, closed functions extend where they are exact on the links, and joining descends.

## Main results

* `SimplicialCochain.isExactOn_univ_of_sphere`, `SimplicialCochain.exists_generator_circle`.
* `SimplicialCochain.isJoinedOn_univ`.
* `SimplicialCochain.IsClosedOn.exists_extend`, `SimplicialCochain.isJoinedOn_of_links`.
-/

noncomputable section

open Finset Geometry Geometry.SimplicialComplex

namespace SimplicialCochain

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {K : SimplicialComplex ℝ E}
  {V W P : Set E} {χ : E → E → ℝ}

omit [AddCommGroup E] [Module ℝ E] in
/-- A listing of two points lists its image. -/
theorem image_two (u : Fin 2 → E) : univ.image u = {u 0, u 1} := by
  ext z; simp [Fin.exists_fin_two, eq_comm]

/-- **Extension over further points.** -/
theorem IsClosedOn.exists_extend (hχ : IsClosedOn K V χ) (hdis : ∀ x ∈ P, x ∉ V)
    (hP : ∀ s ∈ K.faces, ∀ x ∈ s, ∀ y ∈ s, x ∈ P → y ∈ P → x = y)
    (hex : ∀ a ∈ P, ∃ h : E → ℝ, ∀ s ∈ K.faces, a ∈ s → ↑(s.erase a) ⊆ V →
      ∀ x ∈ s.erase a, ∀ y ∈ s.erase a, χ x y = h y - h x) :
    ∃ χ' : E → E → ℝ, IsClosedOn K (V ∪ P) χ' ∧ ∀ x ∈ V, ∀ y ∈ V, χ' x y = χ x y := by
  classical
  choose! h hh using hex
  let χ' : E → E → ℝ := fun x y => if x ∈ P then (if y ∈ P then 0 else h x y)
    else if y ∈ P then -h y x else χ x y
  refine ⟨χ', fun s hs hsV x hx y hy z hz => ?_, fun x hx y hy => ?_⟩
  · by_cases hsP : ∃ a ∈ s, a ∈ P
    · obtain ⟨a, ha, haP⟩ := hsP
      have hrest : ∀ u ∈ s, u ≠ a → u ∈ V ∧ u ∉ P := fun u hu hne =>
        ⟨(hsV hu).resolve_right fun huP => hne (hP s hs u hu a ha huP haP),
          fun huP => hne (hP s hs u hu a ha huP haP)⟩
      -- a primitive on the face
      let Q : E → ℝ := fun u => if u ∈ P then 0 else h a u
      have hQ : ∀ u ∈ s, ∀ v ∈ s, χ' u v = Q v - Q u := fun u hu v hv => by
        rcases eq_or_ne u a with rfl | hu' <;> rcases eq_or_ne v u with rfl | hvu
        · simp [χ', Q, haP]
        · simp [χ', Q, haP, (hrest v hv hvu).2]
        · simp only [χ', Q, if_neg (hrest v hu hu').2, sub_self]
          exact (hh a haP s hs ha (fun w hw => (hrest w (mem_of_mem_erase hw)
            (ne_of_mem_erase hw)).1) v (mem_erase.2 ⟨hu', hu⟩) v (mem_erase.2 ⟨hu', hu⟩)).trans
              (sub_self _)
        · rcases eq_or_ne v a with rfl | hva
          · simp [χ', Q, haP, (hrest u hu hu').2]
          · simp only [χ', Q, if_neg (hrest u hu hu').2, if_neg (hrest v hv hva).2]
            exact hh a haP s hs ha (fun w hw => (hrest w (mem_of_mem_erase hw)
              (ne_of_mem_erase hw)).1) u (mem_erase.2 ⟨hu', hu⟩) v (mem_erase.2 ⟨hva, hv⟩)
      rw [hQ x hx y hy, hQ y hy z hz, hQ x hx z hz]
      ring
    · push Not at hsP
      simp only [χ', if_neg (hsP x hx), if_neg (hsP y hy), if_neg (hsP z hz)]
      exact hχ s hs (fun u hu => (hsV hu).resolve_right (hsP u hu)) x hx y hy z hz
  · simp only [χ', if_neg fun e => hdis x e hx, if_neg fun e => hdis y e hy]

omit [DecidableEq E] in
/-- A function exact on the larger set is exact on the smaller. -/
theorem IsExactOn.mono (h : IsExactOn K W χ) (hVW : V ⊆ W) : IsExactOn K V χ :=
  h.imp fun _ hQ s hs hsV => hQ s hs (hsV.trans hVW)

/-- **Joining descends past points with joined links.** -/
theorem isJoinedOn_of_links (hW : IsJoinedOn K W) (hVW : V ⊆ W) (hWVP : W ⊆ V ∪ P)
    (hP : ∀ s ∈ K.faces, ∀ x ∈ s, ∀ y ∈ s, x ∈ P → y ∈ P → x = y)
    (hlink : ∀ F : E → ℝ, (∀ s ∈ K.faces, ↑s ⊆ V → ∀ x ∈ s, ∀ y ∈ s, F x = F y) → ∀ a ∈ P,
      ∃ m : ℝ, ∀ s ∈ K.faces, a ∈ s → ↑(s.erase a) ⊆ V → ∀ x ∈ s.erase a, F x = m) :
    IsJoinedOn K V := by
  classical
  intro F hF x hx hxV y hy hyV
  choose! m hm using hlink F hF
  let G : E → ℝ := fun u => if u ∈ V then F u else m u
  have hG : ∀ s ∈ K.faces, ↑s ⊆ W → ∀ u ∈ s, ∀ v ∈ s, G u = G v := fun s hs hsW => by
    by_cases hsV : ↑s ⊆ V
    · intro u hu v hv
      simp only [G, if_pos (hsV hu), if_pos (hsV hv)]
      exact hF s hs hsV u hu v hv
    · obtain ⟨a, ha, haV⟩ := Set.not_subset.1 hsV
      have haP : a ∈ P := (hWVP (hsW ha)).resolve_left haV
      have hrest : ↑(s.erase a) ⊆ V := fun w hw =>
        (hWVP (hsW (mem_of_mem_erase hw))).resolve_right fun hwP =>
          ne_of_mem_erase hw (hP s hs w (mem_of_mem_erase hw) a ha hwP haP)
      have key : ∀ u ∈ s, G u = m a := fun u hu => by
        rcases eq_or_ne u a with rfl | hua
        · simp [G, haV]
        · simp only [G, if_pos (hrest (mem_erase.2 ⟨hua, hu⟩))]
          exact hm a haP s hs ha hrest u (mem_erase.2 ⟨hua, hu⟩)
      exact fun u hu v hv => (key u hu).trans (key v hv).symm
  have := hW G hG x hx (hVW hxV) y hy (hVW hyV)
  simpa [G, hxV, hyV] using this

end

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]
  {L : SimplicialComplex ℝ E} {M : SimplicialComplex ℝ F} {V : Finset F} {χ : E → E → ℝ}

omit [DecidableEq E] in
/-- A finite complex with a preconnected polyhedron is joined. -/
theorem isJoinedOn_univ (hL : L.faces.Finite) (hc : IsPreconnected L.space) :
    IsJoinedOn L Set.univ := by
  classical
  intro P hP x hx _ y hy _
  by_contra hne
  set A := ⋃ s ∈ {s ∈ L.faces | ∀ u ∈ s, P u = P x}, convexHull ℝ (s : Set E)
  set B := ⋃ s ∈ {s ∈ L.faces | ∀ u ∈ s, P u ≠ P x}, convexHull ℝ (s : Set E)
  have hclosed : ∀ Q : Finset E → Prop,
      IsClosed (⋃ s ∈ {s ∈ L.faces | Q s}, convexHull ℝ (s : Set E)) := fun Q =>
    Set.Finite.isClosed_biUnion (hL.subset fun _ hs => hs.1)
      fun s _ => s.finite_toSet.isClosed_convexHull ℝ
  obtain ⟨z, -, hzA, hzB⟩ := isPreconnected_closed_iff.1 hc A B (hclosed _) (hclosed _)
    (fun z hz => by
      obtain ⟨s, hs, hzs⟩ := mem_space_iff.1 hz
      obtain ⟨u, hu⟩ := L.nonempty_of_mem_faces hs
      by_cases h : P u = P x
      · exact Or.inl (Set.mem_biUnion (show s ∈ {s ∈ L.faces | ∀ u ∈ s, P u = P x} from
          ⟨hs, fun v hv => (hP s hs (Set.subset_univ _) v hv u hu).trans h⟩) hzs)
      · exact Or.inr (Set.mem_biUnion (show s ∈ {s ∈ L.faces | ∀ u ∈ s, P u ≠ P x} from
          ⟨hs, fun v hv e => h ((hP s hs (Set.subset_univ _) u hu v hv).trans e)⟩) hzs))
    ⟨x, L.subset_space hx (by simp), Set.mem_biUnion (show ({x} : Finset E) ∈
      {s ∈ L.faces | ∀ u ∈ s, P u = P x} from ⟨hx, by simp⟩) (subset_convexHull ℝ _ (by simp))⟩
    ⟨y, L.subset_space hy (by simp), Set.mem_biUnion (show ({y} : Finset E) ∈
      {s ∈ L.faces | ∀ u ∈ s, P u ≠ P x} from ⟨hy, by simpa using fun e : P y = P x => hne e.symm⟩)
      (subset_convexHull ℝ _ (by simp))⟩
  obtain ⟨s, hs, hzs⟩ := Set.mem_iUnion₂.1 hzA
  obtain ⟨t, ht, hzt⟩ := Set.mem_iUnion₂.1 hzB
  obtain ⟨a, ha, hain⟩ := exists_face_isInnerPoint (L.convexHull_subset_space hs.1 hzs)
  obtain ⟨u, hu⟩ := L.nonempty_of_mem_faces ha
  exact ht.2 u (hain.subset ha ht.1 hzt hu) (hs.2 u (hain.subset ha hs.1 hzs hu))

open Classical in
/-- The cochain of a function of two points. -/
def pairCochain (L : SimplicialComplex ℝ E) (χ : E → E → ℝ) (u : Fin 2 → E) : ℝ :=
  if L.IsOrderedFace u then χ (u 0) (u 1) else 0

/-- The cochain of a closed function. -/
theorem pairCochain_mem_cocycles (hχ : IsClosedOn L Set.univ χ) :
    pairCochain L χ ∈ cocycles L ⊥ 1 := by
  classical
  refine ⟨⟨fun u π => ?_, fun u hu => if_neg hu, fun _ hu => hu.2.elim⟩, fun u hu => ?_⟩
  · simp only [pairCochain, isOrderedFace_comp_perm]
    split_ifs with hu
    · have hπ : ∀ π : Equiv.Perm (Fin 2), π = 1 ∨ π = Equiv.swap 0 1 := by decide
      rcases hπ π with rfl | rfl
      · simp
      · rw [Equiv.Perm.sign_swap (by decide)]
        simp [hχ.symm hu.2 (Set.subset_univ _) (x := u 0) (y := u 1) (by simp) (by simp)]
    · simp
  · simp only [coboundary_apply, pairCochain,
      if_pos (isOrderedFace_comp hu Fin.succAbove_right_injective)]
    have := hχ _ hu.2 (Set.subset_univ _) (u 0) (by simp) (u 1) (by simp) (u 2) (by simp)
    erw [Fin.sum_univ_three]
    simp [Fin.succAbove]
    linarith

/-- A function whose cochain is a coboundary is exact. -/
theorem isExactOn_of_mem_coboundaries (hχ : IsClosedOn L Set.univ χ)
    (h : pairCochain L χ ∈ coboundaries L ⊥ 0) : IsExactOn L Set.univ χ := by
  classical
  obtain ⟨ψ, -, hψ⟩ := h
  refine ⟨fun x => ψ ![x], fun s hs hsV x hx y hy => ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · simp [hχ.self hs hsV hx]
  · have hu : L.IsOrderedFace ![x, y] := by
      refine ⟨fun i j e => ?_, L.down_closed hs ?_ (univ_nonempty.image _)⟩
      · fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
      · rw [image_two]
        simp [insert_subset_iff, hx, hy]
    have := hψ _ hu
    rw [pairCochain, if_pos hu, coboundary_apply, Fin.sum_univ_two] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, pow_zero,
      pow_one, one_mul, neg_one_mul] at this
    rw [this, show (![x, y] : Fin 2 → E) ∘ (0 : Fin 2).succAbove = ![y] by
        funext k; fin_cases k; rfl,
      show (![x, y] : Fin 2 → E) ∘ (1 : Fin 2).succAbove = ![x] by funext k; fin_cases k; rfl]
    ring

variable (hV : ∀ s, s ∈ M.faces ↔ s.Nonempty ∧ s ⊆ V ∧ s ≠ V) {h : E → F} {h' : F → E}
include hV

/-- On the proper faces of a simplex a cocycle with coboundary zero at all triples of its vertices
is a coboundary. -/
theorem mem_coboundaries_zero_of_coboundary_eq_zero {z : F} (hz : z ∈ V) {ψ : (Fin 2 → F) → ℝ}
    (hψ : ψ ∈ cocycles M ⊥ 1)
    (h0 : ∀ u : Fin 3 → F, (∀ i, u i ∈ V) → coboundary F 1 ψ u = 0) :
    ψ ∈ coboundaries M ⊥ 0 := by
  classical
  refine ⟨fun y => if M.IsOrderedFace y then ψ (Fin.cons z y) else 0,
    ⟨(hψ.1.1.cons z).indicator isOrderedFace_comp_perm, fun y hy => if_neg hy,
      fun _ hy => hy.2.elim⟩, fun v hv => ?_⟩
  have hcons := coboundary_cons ψ z v
  rw [h0 _ fun i => Fin.cases (by simpa using hz)
    (fun k => by simpa using ((hV _).1 hv.2).2.1 (mem_image_of_mem v (mem_univ k))) i] at hcons
  rw [eq_of_sub_eq_zero hcons.symm, coboundary_apply, coboundary_apply]
  exact sum_congr rfl fun i _ => by
    rw [if_pos (isOrderedFace_comp hv Fin.succAbove_right_injective)]

variable (hL : L.faces.Finite) (hc : ContinuousOn h L.space) (hc' : ContinuousOn h' M.space)
  (hh : Set.MapsTo h L.space M.space) (hh' : Set.MapsTo h' M.space L.space)
  (hinv : Set.LeftInvOn h' h L.space) (hinv' : Set.LeftInvOn h h' M.space)
include hL hc hc' hh hh' hinv hinv'

/-- **Spheres of dimension at least two.** -/
theorem isExactOn_univ_of_sphere (hcard : 4 ≤ V.card) (hχ : IsClosedOn L Set.univ χ) :
    IsExactOn L Set.univ χ := by
  classical
  obtain ⟨z, hz⟩ := card_pos.1 (by omega : 0 < V.card)
  have hM : M.faces.Finite :=
    V.powerset.finite_toSet.subset fun s hs => mem_powerset.2 ((hV s).1 hs).2.1
  obtain ⟨e⟩ := exists_linearEquiv_cohomology hL hM hc hc' hh hh' hinv hinv' 0
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _
    (e (Submodule.Quotient.mk ⟨_, pairCochain_mem_cocycles hχ⟩))
  have haB : a.1 ∈ coboundaries M ⊥ 0 :=
    mem_coboundaries_zero_of_coboundary_eq_zero hV hz a.2 fun u hu => by
      by_cases hi : Function.Injective u
      · refine a.2.2 u ⟨hi, (hV _).2 ⟨univ_nonempty.image _, ?_, fun he => ?_⟩⟩
        · exact image_subset_iff.2 fun i _ => hu i
        · have := congrArg card he
          rw [card_image_of_injective _ hi] at this
          simp at this
          omega
      · exact a.2.1.1.coboundary.eq_zero hi
  rw [(Submodule.Quotient.mk_eq_zero _).2 (show a ∈ (coboundaries M ⊥ 0).comap
    (cocycles M ⊥ 1).subtype from haB), eq_comm, LinearEquiv.map_eq_zero_iff] at ha
  have := (Submodule.Quotient.mk_eq_zero _).1 ha
  exact isExactOn_of_mem_coboundaries hχ this

/-- **Circles.** The closed functions are multiples of one, up to exact ones. -/
theorem exists_generator_circle (hcard : V.card = 3) :
    ∃ u : E → E → ℝ, IsClosedOn L Set.univ u ∧ ∀ χ, IsClosedOn L Set.univ χ →
      ∃ m : ℝ, IsExactOn L Set.univ fun x y => χ x y - m * u x y := by
  classical
  by_cases hall : ∀ χ, IsClosedOn L Set.univ χ → IsExactOn L Set.univ χ
  · exact ⟨fun _ _ => 0, fun _ _ _ _ _ _ _ _ _ => by simp, fun χ hχ => ⟨0, by simpa using hall χ hχ⟩⟩
  push Not at hall
  obtain ⟨u, hu, hune⟩ := hall
  obtain ⟨z, hz⟩ := card_pos.1 (by omega : 0 < V.card)
  have hM : M.faces.Finite :=
    V.powerset.finite_toSet.subset fun s hs => mem_powerset.2 ((hV s).1 hs).2.1
  obtain ⟨e⟩ := exists_linearEquiv_cohomology hL hM hc hc' hh hh' hinv hinv' 0
  let u₀ : Fin 3 → F := fun i => (V.equivFinOfCardEq hcard).symm i
  have hexact : ∀ b : cocycles M ⊥ 1, coboundary F 1 b.1 u₀ = 0 →
      (Submodule.Quotient.mk b : cohomology M ⊥ 0) = 0 := fun b hb =>
    (Submodule.Quotient.mk_eq_zero _).2 (show b.1 ∈ coboundaries M ⊥ 0 from
      mem_coboundaries_zero_of_coboundary_eq_zero hV hz b.2 fun v hv => by
        by_cases hi : Function.Injective v
        · have hp : ∀ i, ∃ k, u₀ k = v i := fun i =>
            ⟨V.equivFinOfCardEq hcard ⟨v i, hv i⟩, by simp [u₀]⟩
          choose π hπ using hp
          have hπb : Function.Bijective π := Finite.injective_iff_bijective.1 fun i j h =>
            hi (by rw [← hπ, ← hπ, h])
          rw [show v = u₀ ∘ Equiv.ofBijective π hπb from funext fun i => (hπ i).symm,
            b.2.1.1.coboundary u₀ (Equiv.ofBijective π hπb), hb, mul_zero]
        · exact b.2.1.1.coboundary.eq_zero hi)
  obtain ⟨au, hau⟩ := Submodule.Quotient.mk_surjective _
    (e (Submodule.Quotient.mk ⟨_, pairCochain_mem_cocycles hu⟩))
  have hne : coboundary F 1 au.1 u₀ ≠ 0 := fun h => hune (by
    rw [hexact au h, eq_comm, LinearEquiv.map_eq_zero_iff] at hau
    have := (Submodule.Quotient.mk_eq_zero _).1 hau
    exact isExactOn_of_mem_coboundaries hu this)
  refine ⟨u, hu, fun χ hχ => ?_⟩
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _
    (e (Submodule.Quotient.mk ⟨_, pairCochain_mem_cocycles hχ⟩))
  set m := coboundary F 1 a.1 u₀ / coboundary F 1 au.1 u₀
  have hd : IsClosedOn L Set.univ fun x y => χ x y - m * u x y := fun s hs hsV x hx y hy w hw => by
    have h₁ := hχ s hs hsV x hx y hy w hw
    have h₂ := hu s hs hsV x hx y hy w hw
    beta_reduce
    rw [← h₁, ← h₂]; ring
  refine ⟨m, isExactOn_of_mem_coboundaries hd ?_⟩
  have h0 := hexact (a - m • au) (by
    rw [Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, div_mul_cancel₀ _ hne, sub_self])
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, ha, hau, ← map_smul, ← map_sub,
    LinearEquiv.map_eq_zero_iff, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub] at h0
  have hmem := (Submodule.Quotient.mk_eq_zero _).1 h0
  rw [Submodule.mem_comap] at hmem
  convert hmem using 1
  funext v
  simp only [pairCochain, Submodule.subtype_apply, Submodule.coe_sub, Submodule.coe_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

end SimplicialCochain
