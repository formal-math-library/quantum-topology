/-
Isometries realised by diffeomorphisms after stabilisation.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Stable.Stabilisation
import Canon.Lemmas.SimplyConnectedFour.Isometry.Generation
import Canon.Lemmas.SimplyConnectedFour.Proofs.Isometry.Stable

/-!
# Wall's theorem on diffeomorphisms of stabilised manifolds

For a simply connected closed four-manifold `X` and all large `n`, every isometry of the form of
`X # n(S² × S²)` is induced by a positive diffeomorphism.  The isometry is corrected pair by pair
until it fixes all but ten pairs; the generation theorem does the rest.  For two stably
diffeomorphic manifolds every isometry between the forms of large stabilisations is then induced
by a diffeomorphism.

## Main results

* `IntegralForm.IsWallGroup.mem_of_system_bound`: a Wall group with many planes is everything.
* `IntegralForm.exists_bound_diffeomorph_of_isometry`: the isometries of one manifold.
* `IntegralForm.exists_bound_diffeomorph_of_stablyDiffeomorphic`: isometries between two.
-/

open Set Function Manifold
open HandleCalculus HandleCalculus.Wall
open BordismB (IsStabilisation)
open scoped Manifold ContDiff

noncomputable section

namespace IntegralForm

/-- **A Wall group containing many planes is the group of all isometries.** -/
theorem IsWallGroup.mem_of_system_bound {V : Type*} [AddCommGroup V] [Module.Free ℤ V]
    [Module.Finite ℤ V] {B : LinearMap.BilinForm ℤ V} {G : Subgroup (V ≃ₗ[ℤ] V)}
    (hW : IsWallGroup B G) (hB : B.IsSymm) (hU : Bijective fun x => B x) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (href : (∃ x, Odd (B x x)) → HasReflections B G ε) {N : ℕ}
    {a b : Fin (N + 10) → V} (hs : IsSystem B ⊤ a b)
    (hN : Module.finrank ℤ ↥(perp B (range (a ∘ Fin.castAdd 10) ∪
      range (b ∘ Fin.castAdd 10))) + 2 ≤ N)
    {h : V ≃ₗ[ℤ] V} (hh : h ∈ isometries B) : h ∈ G := by
  suffices H : ∀ j, j ≤ N → ∃ g ∈ G, ∀ i : Fin (N + 10), i.val < j →
      g (h (a i)) = a i ∧ g (h (b i)) = b i by
    obtain ⟨g, hg, hgi⟩ := H N le_rfl
    suffices g * h ∈ G by simpa using mul_mem (inv_mem hg) this
    refine hW.mem_of_fixes_planes hB hU hε href (hs.comp (Fin.castAdd_injective N 10)) hN
      (u := a ∘ Fin.natAdd N) (w := b ∘ Fin.natAdd N)
      ⟨fun i => hs.pair _, fun i => ?_, fun i j hij =>
        hs.orth _ _ ((Fin.natAdd_injective 10 N).ne hij)⟩
      ((isometries B).mul_mem (hW.le hg) hh) fun i => hgi _ i.isLt
    have hne : ∀ j : Fin N, Fin.natAdd N i ≠ Fin.castAdd 10 j := fun j e => by
      have := congrArg Fin.val e
      simp at this
      omega
    constructor <;> refine mem_perp_system.2 fun j => ?_
    exacts [⟨(hs.orth _ _ (hne j)).1, (hs.orth _ _ (hne j)).2.1⟩,
      ⟨(hs.orth _ _ (hne j)).2.2.1, (hs.orth _ _ (hne j)).2.2.2⟩]
  intro j
  induction j with
  | zero => exact fun _ => ⟨1, one_mem G, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ j ih =>
    intro hj
    obtain ⟨g, hg, hgi⟩ := ih (Nat.le_of_succ_le hj)
    let e : Fin j → Fin (N + 10) := Fin.castLE (by omega)
    set L := perp B (range (a ∘ e) ∪ range (b ∘ e))
    have hi : g * h ∈ isometries B := (isometries B).mul_mem (hW.le hg) hh
    have hmem : ∀ x ∈ L, g (h x) ∈ L := fun x hx => mem_perp_system.2 fun i => by
      have hx' := mem_perp_system.1 hx i
      constructor
      · rw [← hi x _] at hx'
        simpa [e, hgi (e i) i.isLt] using hx'.1
      · obtain ⟨-, h₂⟩ := hx'
        rw [← hi x _] at h₂
        simpa [e, hgi (e i) i.isLt] using h₂
    have hout : ∀ k : Fin (N + 10), j ≤ k.val → a k ∈ L ∧ b k ∈ L := fun k hk => by
      have hne : ∀ i : Fin j, k ≠ e i := fun i he => by
        have : k.val = i.val := congrArg Fin.val he
        omega
      exact ⟨mem_perp_system.2 fun i => ⟨(hs.orth _ _ (hne i)).1, (hs.orth _ _ (hne i)).2.1⟩,
        mem_perp_system.2 fun i => ⟨(hs.orth _ _ (hne i)).2.2.1, (hs.orth _ _ (hne i)).2.2.2⟩⟩
    let k₀ : Fin (N + 10) := ⟨j, by omega⟩
    let k₁ : Fin (N + 10) := ⟨j + 1, by omega⟩
    have hk : k₀ ≠ k₁ := fun he => by simpa [k₀, k₁] using congrArg Fin.val he
    have T := hW.twoPlanes hB (hs.comp (e := ![k₀, k₁]) (fun x y hxy => by
      fin_cases x <;> fin_cases y <;> simp_all [hk.symm])) (i := 0) (j := 1) (by simp)
    have T' : TwoPlanes B G L (a k₀) (b k₀) (a k₁) (b k₁) :=
      ⟨T.pair, T.pair₁, T.ee₁, T.ef₁, T.fe₁, T.ff₁, hout k₀ le_rfl, hout k₁ (Nat.le_succ j),
        ⟨T.trans.1.mono le_top, T.trans.2.mono le_top⟩,
        ⟨T.trans₁.1.mono le_top, T.trans₁.2.mono le_top⟩⟩
    obtain ⟨g', hg', hgL, hga, hgb⟩ := T'.exists_map_pair hB hW.le
      (hmem _ (hout k₀ le_rfl).1) (hmem _ (hout k₀ le_rfl).2) ((hs.pair k₀).map hi)
    refine ⟨g' * g, mul_mem hg' hg, fun i hij => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hlt | heq
    · show g' (g (h (a i))) = a i ∧ g' (g (h (b i))) = b i
      rw [(hgi i hlt).1, (hgi i hlt).2]
      refine ⟨hgL.1 _ fun y hy => ?_, hgL.1 _ fun y hy => ?_⟩
      · rw [hB.eq]
        exact hy _ (Or.inl ⟨⟨i.val, hlt⟩, rfl⟩)
      · rw [hB.eq]
        exact hy _ (Or.inr ⟨⟨i.val, hlt⟩, rfl⟩)
    · obtain rfl : i = k₀ := Fin.ext heq
      exact ⟨hga, hgb⟩

variable {X Y : ClosedFour}

/-- **Wall's theorem on diffeomorphisms**: after enough stabilisations of a simply connected closed
four-manifold every isometry of the form is induced by a positive diffeomorphism. -/
theorem exists_bound_diffeomorph_of_isometry [SimplyConnectedSpace X.carrier] :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ {W : ClosedFour}, IsStabilisation n X W →
      ∀ {Q : LinearMap.BilinForm ℤ (H₂ W.carrier)}, IsHomologyIntersectionForm W.orientation Q →
      ∀ g : H₂ W.carrier ≃ₗ[ℤ] H₂ W.carrier, (∀ x y, Q (g x) (g y) = Q x y) →
      ∃ φ : W.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W.carrier, W.orientation.Preserves W.orientation φ ∧
        ∀ x, push₂ (⟨φ, φ.continuous⟩ : C(W.carrier, W.carrier)) x = g x := by
  refine ⟨Module.finrank ℤ (Classes X) + 32, fun n hn W h Q hQ g hg => ?_⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 10 := ⟨n - 10, by omega⟩
  have := simplyConnectedSpace_stabilisation h
  have := finite_classes W
  have := free_classes hQ
  have := finite_classes X
  obtain ⟨Q₀, hQ₀, -⟩ := existsUnique_form X.orientation
  have := free_classes hQ₀
  have hB := classesForm_isSymm hQ
  obtain ⟨a, b, f, hs, -, hf⟩ := exists_exchangedSystem h hQ
  set B := classesForm Q
  have h' : IsStabilisation ((N + 8) + 2) X W := h
  have hW := isWallGroup_diffeoIsometries h' hQ
  obtain ⟨ε, hε, href⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ((∃ x, Odd (B x x)) → HasReflections B (diffeoIsometries W) ε) := by
    by_cases ho : ∃ x, Odd (B x x)
    · obtain ⟨ε, hε, hr⟩ := exists_hasReflections h' hQ ho
      exact ⟨ε, hε, fun _ => hr⟩
    · exact ⟨1, Or.inl rfl, fun ho' => absurd ho' ho⟩
  set P := perp B (range (a ∘ Fin.castAdd 10) ∪ range (b ∘ Fin.castAdd 10))
  let F : P →ₗ[ℤ] Classes X × ((Fin 10 → ℤ) × (Fin 10 → ℤ)) :=
    (f.prod ((LinearMap.pi fun i => B.flip (a (Fin.natAdd N i))).prod
      (LinearMap.pi fun i => B.flip (b (Fin.natAdd N i))))).comp P.subtype
  have hF : Injective F := (injective_iff_map_eq_zero F).2 fun z hz => by
    simp [F, funext_iff] at hz
    refine Subtype.ext (hf z.1 (mem_perp_system.2 fun i => ?_) hz.1)
    induction i using Fin.addCases with
    | left i => exact mem_perp_system.1 z.2 i
    | right i => exact ⟨hz.2.1 i, hz.2.2 i⟩
  have hrank : Module.finrank ℤ P + 2 ≤ N := by
    have := LinearMap.finrank_le_finrank_of_injective hF
    simp [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at this
    omega
  let g' : Classes W ≃ₗ[ℤ] Classes W :=
    ((classesEquiv W).symm.trans (g.toAddEquiv.trans (classesEquiv W))).toIntLinearEquiv
  have hgW : g' ∈ isometries B := fun x y => by
    obtain ⟨x, rfl⟩ := (classesEquiv W).surjective x
    obtain ⟨y, rfl⟩ := (classesEquiv W).surjective y
    simp [g', B, hg]
  obtain ⟨φ, hφ, hφg⟩ :=
    hW.mem_of_system_bound hB (classesForm_bijective hQ) hε href hs hrank hgW
  exact ⟨φ, hφ, fun x => (classesEquiv W).injective ((hφg x).trans (by simp [g']))⟩

/-- **Isometries between stabilisations**: for stably diffeomorphic simply connected closed
four-manifolds, every isometry between the forms of large equal stabilisations is induced by a
positive diffeomorphism. -/
theorem exists_bound_diffeomorph_of_stablyDiffeomorphic [SimplyConnectedSpace X.carrier]
    [SimplyConnectedSpace Y.carrier] (e : X.IsStablyDiffeomorphic Y) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ {X' Y' : ClosedFour},
      IsStabilisation n X X' → IsStabilisation n Y Y' →
      ∀ {Q : LinearMap.BilinForm ℤ (H₂ X'.carrier)} {Q' : LinearMap.BilinForm ℤ (H₂ Y'.carrier)},
      IsHomologyIntersectionForm X'.orientation Q → IsHomologyIntersectionForm Y'.orientation Q' →
      ∀ g : H₂ X'.carrier ≃ₗ[ℤ] H₂ Y'.carrier, (∀ x y, Q' (g x) (g y) = Q x y) →
      ∃ φ : X'.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Y'.carrier,
        X'.orientation.Preserves Y'.orientation φ ∧
        ∀ x, push₂ (⟨φ, φ.continuous⟩ : C(X'.carrier, Y'.carrier)) x = g x := by
  obtain ⟨m, V, V', hV, hV', hVV'⟩ := e
  obtain ⟨n₁, h₁⟩ := exists_bound_diffeomorph_of_isometry (X := Y)
  refine ⟨max m n₁, fun n hn X' Y' hX hY Q Q' hQ hQ' g hg => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  have := simplyConnectedSpace_stabilisation hV
  obtain ⟨v, hv⟩ := exists_isInteriorPoint V
  obtain ⟨U, hU, -⟩ := exists_stabilisation hv k
  have hYU : IsStabilisation (m + k) Y U := stabilisation_add hV' (hU.of_equiv_left hVV')
  have huniq : ∀ {Z A A' : ClosedFour} [ConnectedSpace Z.carrier],
      IsStabilisation (m + k) Z A → IsStabilisation (m + k) Z A' → A.Equiv A' := by
    intro Z A A' _ hA hA'
    have h0 : IsPlanesSum 0 0 Z Z := ⟨Z, BordismB.Equiv.refl Z, BordismB.Equiv.refl Z⟩
    obtain ⟨_, e₁, e₂⟩ := h0.stabilisation hA hA'
    exact BordismB.Equiv.trans e₁ e₂
  have hXY : X'.Equiv Y' :=
    BordismB.Equiv.trans (huniq hX (stabilisation_add hV hU)) (huniq hYU hY)
  obtain ⟨χ, hχ, -⟩ := BordismB.exists_boundary_fix hXY
  let c : H₂ X'.carrier →+ H₂ Y'.carrier :=
    (push₂ (⟨χ, χ.continuous⟩ : C(X'.carrier, Y'.carrier))).toAddMonoidHom
  let c' : H₂ Y'.carrier →+ H₂ X'.carrier :=
    (push₂ (⟨χ.symm, χ.symm.continuous⟩ : C(Y'.carrier, X'.carrier))).toAddMonoidHom
  have hcc' : ∀ y, c (c' y) = y := fun y => by
    simp only [c, c', LinearMap.toAddMonoidHom_coe]
    rw [push₂_comp, show (⟨χ, χ.continuous⟩ : C(X'.carrier, Y'.carrier)).comp
      ⟨χ.symm, χ.symm.continuous⟩ = ContinuousMap.id _ from
        ContinuousMap.ext fun p => χ.apply_symm_apply p, push₂_id]
  have hc'c : ∀ x, c' (c x) = x := fun x => by
    simp only [c, c', LinearMap.toAddMonoidHom_coe]
    rw [push₂_comp, show (⟨χ.symm, χ.symm.continuous⟩ : C(Y'.carrier, X'.carrier)).comp
      ⟨χ, χ.continuous⟩ = ContinuousMap.id _ from
        ContinuousMap.ext fun p => χ.symm_apply_apply p, push₂_id]
  let c'' : H₂ Y'.carrier ≃+ H₂ X'.carrier :=
    { toFun := c', invFun := c, left_inv := hcc', right_inv := hc'c, map_add' := map_add c' }
  let k' : H₂ Y'.carrier ≃ₗ[ℤ] H₂ Y'.carrier := (c''.trans g.toAddEquiv).toIntLinearEquiv
  obtain ⟨φ, hφ, hφg⟩ := h₁ (m + k) (le_of_max_le_right hn) hY hQ' k' fun x y => by
    show Q' (g (c' x)) (g (c' y)) = Q' x y
    rw [hg]
    exact hQ'.apply_map_diffeomorph hQ χ.symm hχ.diffeomorph_symm x y
  refine ⟨χ.trans φ, fun x => (hχ.diffeomorph_trans hφ) x, fun x => ?_⟩
  rw [show (⟨χ.trans φ, (χ.trans φ).continuous⟩ : C(X'.carrier, Y'.carrier)) =
    (⟨φ, φ.continuous⟩ : C(Y'.carrier, Y'.carrier)).comp ⟨χ, χ.continuous⟩ from rfl,
    ← push₂_comp, hφg]
  show g (c' (c x)) = g x
  rw [hc'c]

end IntegralForm
