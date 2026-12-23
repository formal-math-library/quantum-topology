/-
Two squares give boundary groups of the colour cover that meet trivially.
-/
import Canon.Bridge.Proofs.Manifold3.ColourCover.NotSeifert
import Canon.Lemmas.Manifold3.ColourCover.Dichotomy

/-!
# The boundary groups over two squares

A boundary group at a square is free abelian of rank two and contains the two translations of
the square, so it has a power of each of its elements among theirs.  Two different squares meet
the even elements trivially; so the boundary groups over them meet trivially, and the colour cover
is neither Seifert fibred nor virtually a boundary.

## Main results

* `Manifold3.ColourPattern.not_isVirtuallyBoundary_cover`.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

open Set Topology TopManifold CoxeterExtension
open FundamentalGroup (map fundamentalGroupMulEquivOfPath peripheralSubgroupB peripheralStructureB)
open NormalSurfaces.TorusUniqueness (IsToralPiece IsVirtuallyBoundary)

namespace Manifold3.ColourPattern

/-- In a free abelian group of rank two two independent elements have a power of every element
among their products. -/
private theorem exists_zpow_mem_closure_pair {G : Type*} [Group G] {L : Subgroup G}
    (E : L ≃* Multiplicative (ℤ × ℤ)) {T U : G} (hT : T ∈ L) (hU : U ∈ L)
    (hind : ∀ i j : ℤ, T ^ i * U ^ j = 1 → i = 0 ∧ j = 0) {g : G} (hg : g ∈ L) :
    ∃ n : ℤ, n ≠ 0 ∧ g ^ n ∈ Subgroup.closure ({T, U} : Set G) := by
  set a := (E ⟨T, hT⟩).toAdd
  set c := (E ⟨U, hU⟩).toAdd
  set x := (E ⟨g, hg⟩).toAdd
  have key : ∀ i j k : ℤ, k • x = i • a + j • c → g ^ k = T ^ i * U ^ j := fun i j k h => by
    have : (⟨g, hg⟩ : L) ^ k = ⟨T, hT⟩ ^ i * ⟨U, hU⟩ ^ j := E.injective <|
      Multiplicative.toAdd.injective <| by
        simpa only [map_mul, map_zpow, toAdd_mul, toAdd_zpow] using h
    simpa using congrArg Subtype.val this
  have rel : ∀ i j : ℤ, i • a + j • c = 0 → i = 0 ∧ j = 0 := fun i j h =>
    hind i j ((key i j 0 (by rw [zero_smul, h])).symm.trans (zpow_zero g))
  have comb : ∀ i j : ℤ, i • a + j • c = (i * a.1 + j * c.1, i * a.2 + j * c.2) := fun i j => by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine ⟨a.1 * c.2 - a.2 * c.1, fun h => ?_, ?_⟩
  · obtain ⟨-, h₂⟩ := rel c.2 (-a.2) (by
      rw [comb]; exact Prod.ext (show _ = (0 : ℤ) by linarith) (show _ = (0 : ℤ) by ring))
    obtain ⟨-, h₁⟩ := rel c.1 (-a.1) (by
      rw [comb]; exact Prod.ext (show _ = (0 : ℤ) by ring) (show _ = (0 : ℤ) by linarith))
    exact one_ne_zero (rel 1 0 (by
      rw [comb]; exact Prod.ext (show _ = (0 : ℤ) by linarith) (show _ = (0 : ℤ) by linarith))).1
  · have hk : (a.1 * c.2 - a.2 * c.1) • x =
        (x.1 * c.2 - x.2 * c.1) • a + (x.2 * a.1 - x.1 * a.2) • c := by
      rw [comb]
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    rw [key _ _ _ hk]
    exact mul_mem (zpow_mem (Subgroup.subset_closure (mem_insert T _)) _)
      (zpow_mem (Subgroup.subset_closure (mem_insert_of_mem T (mem_singleton U))) _)

variable {N W : Type} [TopologicalSpace N] [TopologicalSpace W] {P : ColourPattern N} {p : W → N}
  [SimplyConnectedSpace W] [SimplyConnectedSpace (P.Chambers p)]

/-- A loop of a boundary component over a square has a power among the translations. -/
private theorem exists_zpow_mem_translations (hp : IsCoveringMap p)
    (hq : IsQuotientCoveringMap (P.toCover p) (P.Even p)) (hX : IsToralPiece P.Cover)
    {a c v v' : P.LiftedFace p}
    (hs : IsMedialSquare (P.faceGraph p) (LiftedFace.colour P) a c v v') {e : P.Chambers p}
    (h : P.toCover p e ∈ boundary 3 P.Cover)
    (hT : ∀ T ∈ ({gen (P.isInvariant_faceGraph p) a * gen (P.isInvariant_faceGraph p) c,
      gen (P.isInvariant_faceGraph p) v * gen (P.isInvariant_faceGraph p) v'} :
        Set (P.Symmetry p)),
      ∃ u : FundamentalGroup (boundary 3 P.Cover) ⟨P.toCover p e, h⟩,
        (hq.deckHom e (map (⟨Subtype.val, continuous_subtype_val⟩ :
          C(boundary 3 P.Cover, P.Cover)) ⟨P.toCover p e, h⟩ u) : P.Symmetry p) = T)
    {g : FundamentalGroup P.Cover (P.toCover p e)}
    (hg : g ∈ (map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(boundary 3 P.Cover, P.Cover)) ⟨P.toCover p e, h⟩).range) :
    ∃ n : ℤ, n ≠ 0 ∧ (hq.deckHom e g : P.Symmetry p) ^ n ∈ Subgroup.closure
      ({gen (P.isInvariant_faceGraph p) a * gen (P.isInvariant_faceGraph p) c,
        gen (P.isInvariant_faceGraph p) v * gen (P.isInvariant_faceGraph p) v'} :
          Set (P.Symmetry p)) := by
  let f : FundamentalGroup P.Cover (P.toCover p e) →* P.Symmetry p :=
    (P.Even p).subtype.comp (hq.deckHom e)
  have hf : Function.Injective f := Subtype.val_injective.comp (hq.deckHom_injective e)
  have hinj : ∀ (S : Set P.Cover), S = Canon.manifoldBoundary 3 P.Cover → ∀ y : S,
      Nonempty ((map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, P.Cover)) y).range ≃*
        Multiplicative (ℤ × ℤ)) := by
    rintro S rfl y
    exact (hX.nonempty_mulEquiv y).map
      fun E => (MonoidHom.ofInjective (hX.isPi1Injective y)).symm.trans E
  obtain ⟨E⟩ := hinj _ hX.boundary_eq ⟨P.toCover p e, h⟩
  set R := (map (⟨Subtype.val, continuous_subtype_val⟩ : C(boundary 3 P.Cover, P.Cover))
    ⟨P.toCover p e, h⟩).range
  have hmem : ∀ T ∈ ({gen (P.isInvariant_faceGraph p) a * gen (P.isInvariant_faceGraph p) c,
      gen (P.isInvariant_faceGraph p) v * gen (P.isInvariant_faceGraph p) v'} :
        Set (P.Symmetry p)), T ∈ R.map f := fun T hTm => by
    obtain ⟨u, hu⟩ := hT T hTm
    exact ⟨_, ⟨u, rfl⟩, hu⟩
  exact exists_zpow_mem_closure_pair ((R.equivMapOfInjective f hf).symm.trans E)
    (hmem _ (mem_insert _ _)) (hmem _ (mem_insert_of_mem _ rfl))
    (fun i j => (P.isMedialGraph_faceGraph hp).translations_independent hs)
    (Subgroup.mem_map_of_mem f hg)

/-- **The boundary groups over two different squares meet trivially.** -/
theorem exists_peripheral_inf_eq_bot (hp : IsCoveringMap p)
    (hq : IsQuotientCoveringMap (P.toCover p) (P.Even p)) (hX : IsToralPiece P.Cover)
    (htf : ∀ (δ : Port.deckTransformations p) (n : ℕ), n ≠ 0 → δ ^ n = 1 → δ = 1)
    {a c v v' a' c' w w' : P.LiftedFace p}
    (hs : IsMedialSquare (P.faceGraph p) (LiftedFace.colour P) a c v v')
    (hs' : IsMedialSquare (P.faceGraph p) (LiftedFace.colour P) a' c' w w')
    (hne : ({a, c, v, v'} : Set (P.LiftedFace p)) ≠ {a', c', w, w'})
    (h : HasSquareLoops hq a c v v') (h' : HasSquareLoops hq a' c' w w') :
    ∃ (x : P.Cover) (C C' : Set (Subgroup (FundamentalGroup P.Cover x))),
      C ∈ peripheralStructureB 3 P.Cover x ∧ C' ∈ peripheralStructureB 3 P.Cover x ∧
        ∃ K ∈ C, ∃ K' ∈ C', K ⊓ K' = ⊥ := by
  have hM := P.isMedialGraph_faceGraph hp
  obtain ⟨e, he, hT⟩ := h
  obtain ⟨e', he', hT'⟩ := h'
  let Ω : Path e e' := PathConnectedSpace.somePath e e'
  let γ : Path (P.toCover p e') (P.toCover p e) := Ω.symm.map hq.continuous
  refine ⟨P.toCover p e, _, _, ⟨⟨_, he⟩, Path.refl _, rfl⟩, ⟨⟨_, he'⟩, γ, rfl⟩,
    _, ⟨1, rfl⟩, _, ⟨1, rfl⟩, (Subgroup.eq_bot_iff_forall _).2 ?_⟩
  rintro g ⟨⟨g₁, hg₁, e₁⟩, ⟨g₂, hg₂, e₂⟩⟩
  obtain ⟨k₁, hk₁, rfl⟩ := hg₁
  obtain ⟨k₂, hk₂, rfl⟩ := hg₂
  have hone : ∀ u : FundamentalGroup P.Cover (P.toCover p e), MulAut.conj 1 u = u := fun u => by
    rw [map_one]
    rfl
  replace e₁ : fundamentalGroupMulEquivOfPath (Path.refl _) k₁ = g := (hone _).symm.trans e₁
  replace e₂ : fundamentalGroupMulEquivOfPath γ k₂ = g := (hone _).symm.trans e₂
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_refl] at e₁
  subst e₁
  have hk : hq.deckHom e k₁ = hq.deckHom e' k₂ := by
    rw [← e₂, hq.deckHom_mulEquivOfPath (e := e') (e' := e) (h := 1)
      (Ω.symm.cast rfl (one_smul _ _)) γ (fun t => rfl) k₂, inv_one, one_mul, mul_one]
  obtain ⟨n, hn, hmem⟩ := exists_zpow_mem_translations hp hq hX hs he hT hk₁
  obtain ⟨m, hm, hmem'⟩ := exists_zpow_mem_translations hp hq hX hs' he' hT' hk₂
  rw [← hk] at hmem'
  set z : P.Symmetry p := (hq.deckHom e k₁ : P.Symmetry p)
  have hle : ∀ {a c v v' : P.LiftedFace p},
      Subgroup.closure ({gen (P.isInvariant_faceGraph p) a * gen (P.isInvariant_faceGraph p) c,
        gen (P.isInvariant_faceGraph p) v * gen (P.isInvariant_faceGraph p) v'} :
          Set (P.Symmetry p)) ≤
        Subgroup.closure (gen (P.isInvariant_faceGraph p) '' {a, c, v, v'}) := fun {a c v v'} => by
    have hmem : ∀ u ∈ ({a, c, v, v'} : Set (P.LiftedFace p)),
        gen (P.isInvariant_faceGraph p) u ∈
          Subgroup.closure (gen (P.isInvariant_faceGraph p) '' {a, c, v, v'}) :=
      fun u hu => Subgroup.subset_closure (mem_image_of_mem _ hu)
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact mul_mem (hmem a (by simp)) (hmem c (by simp))
    · exact mul_mem (hmem v (by simp)) (hmem v' (by simp))
  have hker : z ^ (n * m) ∈ (colourHom hM.invariant (LiftedFace.colour P) hM.colour_smul).ker :=
    zpow_mem (hq.deckHom e k₁).2 _
  have h1 : z ^ (n * m) = 1 := hM.eq_one_of_mem_squares
    (fun u v => P.encard_common_shaded hp) htf hs hs' hne
    (by rw [zpow_mul]; exact zpow_mem (hle hmem) m)
    (by rw [mul_comm, zpow_mul]; exact zpow_mem (hle hmem') n) hker
  have hz1 : z = 1 := by
    obtain ⟨l, hl, hl1⟩ := isOfFinOrder_iff_pow_eq_one.1
      (isOfFinOrder_iff_zpow_eq_one.2 ⟨n * m, mul_ne_zero hn hm, h1⟩)
    exact eq_one_of_pow_eq_one_of_colour hM.invariant (LiftedFace.colour P) hM.colour_smul
      hM.colour_ne htf (hq.deckHom e k₁).2 hl.ne' hl1
  exact hq.deckHom_injective e ((Subtype.ext hz1).trans (map_one (hq.deckHom e)).symm)

/-- **The colour cover is not virtually a boundary.** -/
theorem not_isVirtuallyBoundary_cover (hp : IsCoveringMap p)
    (hq : IsQuotientCoveringMap (P.toCover p) (P.Even p)) (hX : IsToralPiece P.Cover)
    (htf : ∀ (δ : Port.deckTransformations p) (n : ℕ), n ≠ 0 → δ ^ n = 1 → δ = 1)
    (hsquare : ∀ a c v v', IsMedialSquare (P.faceGraph p) (LiftedFace.colour P) a c v v' →
      HasSquareLoops hq a c v v')
    (htwo : ∃ a c v v' a' c' w w' : P.LiftedFace p,
      IsMedialSquare (P.faceGraph p) (LiftedFace.colour P) a c v v' ∧
        IsMedialSquare (P.faceGraph p) (LiftedFace.colour P) a' c' w w' ∧
          ({a, c, v, v'} : Set (P.LiftedFace p)) ≠ {a', c', w, w'}) :
    IsEmpty (Manifold3.SeifertFibration P.Cover) ∧ ¬ IsVirtuallyBoundary P.Cover := by
  obtain ⟨a, c, v, v', a', c', w, w', hs, hs', hne⟩ := htwo
  obtain ⟨x, C, C', hC, hC', K, hK, K', hK', h⟩ := exists_peripheral_inf_eq_bot hp hq hX htf hs hs'
    hne (hsquare _ _ _ _ hs) (hsquare _ _ _ _ hs')
  exact ⟨hX.isEmpty_seifertFibration_of_inf_eq_bot hC hC' hK hK' h,
    hX.not_isVirtuallyBoundary_of_inf_eq_bot hC hC' hK hK' h⟩

end Manifold3.ColourPattern
