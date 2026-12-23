/-
The groups of what is left off corresponding bands.
-/
import Canon.Manifold3.Fibration.Proofs.CutTreeMap
import Canon.Manifold3.ThurstonNorm.Proofs.ProductRecognition.EndClasses
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductCut

/-!
# What is left off corresponding bands has the same group

A map that is bijective on fundamental groups and carries a band into a band, height for height,
with the group of the middle onto that of the middle below, gives a bijection of the trees of the
two middles.  So what is left off one band is path connected exactly when what is left off the
other is, and then the map is bijective on their fundamental groups.

## Main results

* `Canon.SurfaceBand.isPathConnected_core`
* `Canon.SurfaceBand.isPathConnected_core_iff_of_map`
* `Canon.SurfaceBand.bijective_map_core_of_map`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon.SurfaceBand

/-- A map that is bijective on the fundamental group at each point of a path connected space is
bijective on the classes of paths between any two points. -/
private theorem bijective_map_pathClasses {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] (f : C(X, Y))
    (h : ∀ x, Bijective (FundamentalGroup.map f x)) (x y : X) :
    Bijective fun γ : Quotient x y => γ.map f := by
  let v : Quotient y x := .mk (PathConnectedSpace.somePath y x)
  have hl : ∀ γ : Quotient x y, γ = (γ.trans v).trans v.symm := fun γ => by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  refine ⟨fun γ δ hγδ => ?_, fun η => ?_⟩
  · have h1 : γ.trans v = δ.trans v := (h x).1 (by
      show (γ.trans v).map f = (δ.trans v).map f
      rw [quotient_map_trans, quotient_map_trans, show γ.map f = δ.map f from hγδ])
    rw [hl γ, hl δ, h1]
  · obtain ⟨α, hα⟩ := (h x).2 (FundamentalGroup.fromPath (η.trans (v.map f)))
    refine ⟨Path.Homotopic.Quotient.trans α v.symm, ?_⟩
    show (Path.Homotopic.Quotient.trans α v.symm).map f = η
    rw [quotient_map_trans, show Path.Homotopic.Quotient.map α f = η.trans (v.map f) from hα,
      quotient_map_symm, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

/-- What is left off a band is path connected when the complement of its middle is connected. -/
theorem isPathConnected_core {M : Type*} [TopologicalSpace M] [LocallyPathConnectedSpace M]
    {S : Set M} (u : SurfaceBand (∅ : Set M) S) (hS : IsClosed S) [Nonempty S]
    (h : IsPreconnected Sᶜ) : IsPathConnected u.core := by
  obtain ⟨s⟩ := ‹Nonempty S›
  have hs : u.band (s, ⟨1, by norm_num⟩) ∈ u.core := (u.band_mem_core_iff _).2 (by simp)
  refine ⟨_, hs, fun {y} hy => ?_⟩
  have hp : IsPathConnected Sᶜ :=
    hS.isOpen_compl.isConnected_iff_isPathConnected.1 ⟨⟨_, u.core_subset_compl hs⟩, h⟩
  obtain ⟨η, hη⟩ := hp.joinedIn _ (u.core_subset_compl hs) y (u.core_subset_compl hy)
  obtain ⟨η', hη', -⟩ := u.exists_path_core hs hy η hη
  exact ⟨η', hη'⟩

variable {P X : Type*} [TopologicalSpace P] [T2Space P] [PathConnectedSpace P]
  [LocallyPathConnectedSpace P] [TopologicalSpace X] [T2Space X] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X]
  (hlocP : ∀ x : P, ∃ N ∈ 𝓝 x, ∀ (a : P) (l : Path a a), range l ⊆ N →
    l.Homotopic (Path.refl a))
  (hlocX : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ (a : X) (l : Path a a), range l ⊆ N →
    l.Homotopic (Path.refl a))
  (f : C(P, X)) (hf : ∀ x, Bijective (FundamentalGroup.map f x))
  {K : Set P} {A : Set X} (uP : SurfaceBand (∅ : Set P) K) (u : SurfaceBand (∅ : Set X) A)
  (hK : IsCompact K) (hA : IsCompact A) [PathConnectedSpace K] [PathConnectedSpace A]
  (hKA : MapsTo f K A) (hKc : MapsTo f Kᶜ Aᶜ) (hcore : MapsTo f uP.core u.core)
  (hband : ∀ (s : K) t, f (uP.band (s, t)) = u.band (⟨f s, hKA s.2⟩, t))
  (hsurj : ∀ x : K, Surjective (FundamentalGroup.map
    (⟨hKA.restrict f K A, f.continuous.restrict hKA⟩ : C(K, A)) x))

include hf hK hA hsurj in
omit [T2Space P] [LocallyPathConnectedSpace P] [T2Space X] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] [PathConnectedSpace A] in
/-- The map of the pieces of the middles is injective. -/
private theorem injective_map_middle (x₀ : P) :
    Injective (Piece.map (x₀ := x₀) f
      (show MapsTo f (uP.twoSidedCut hK).surface (u.twoSidedCut hA).surface from hKA)) := by
  intro e e' h
  obtain ⟨x, hx, p, rfl⟩ := e.exists_of
  obtain ⟨y, hy, q, rfl⟩ := e'.exists_of
  obtain ⟨η, hη, h⟩ := Piece.of_eq_of_iff.1
    (h : Piece.of _ (p.map f) = Piece.of _ (q.map f))
  have hxy : JoinedIn K x y := (isPathConnected_iff_pathConnectedSpace.2 ‹_›).joinedIn x hx y hy
  let ζ : Path (⟨x, hx⟩ : K) ⟨y, hy⟩ :=
    ⟨⟨fun t => ⟨hxy.somePath t, hxy.somePath_mem t⟩, hxy.somePath.continuous.subtype_mk _⟩,
      Subtype.ext hxy.somePath.source, Subtype.ext hxy.somePath.target⟩
  let g : C(K, A) := ⟨hKA.restrict f K A, f.continuous.restrict hKA⟩
  let η' : Path (g ⟨x, hx⟩) (g ⟨y, hy⟩) :=
    ⟨⟨fun t => ⟨η t, hη t⟩, η.continuous.subtype_mk _⟩, Subtype.ext η.source,
      Subtype.ext η.target⟩
  obtain ⟨m, hm⟩ := hsurj ⟨x, hx⟩
    (FundamentalGroup.fromPath ((qmk η').trans ((qmk ζ).map g).symm))
  induction m using Path.Homotopic.Quotient.ind with | mk m => ?_
  refine Piece.of_eq_of_iff.2 ⟨(m.trans ζ).map continuous_subtype_val, fun t => ((m.trans ζ) t).2,
    (bijective_map_pathClasses f hf _ _).1 ?_⟩
  show q.map f = (p.trans (qmk ((m.trans ζ).map continuous_subtype_val))).map f
  rw [h, quotient_map_trans]
  congr 1
  have e1 : ((qmk m).trans (qmk ζ)).map g = qmk η' := by
    rw [quotient_map_trans]
    have hm' : (qmk m).map g = (qmk η').trans ((qmk ζ).map g).symm := hm
    rw [hm', Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  rw [← Path.Homotopic.Quotient.mk_trans] at e1
  have e2 := congrArg
    (fun r => Path.Homotopic.Quotient.map r (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X))) e1
  exact e2.symm

include hlocP hlocX hf hK hA hband hsurj hKc in
omit [PathConnectedSpace A] in
/-- The map of the pieces off the middles is injective. -/
private theorem injective_map_off (x₀ : P) :
    Injective (Piece.map (x₀ := x₀) f
      (show MapsTo f (uP.twoSidedCut hK).surfaceᶜ (u.twoSidedCut hA).surfaceᶜ from hKc)) := by
  intro v w h
  refine (uP.twoSidedCut hK).apply_eq_of_map_compl_eq (u.twoSidedCut hA) f hlocP hlocX hKA hKc
    (fun s t => hband s _) id (fun _ _ e => congrArg _ e) (fun e e' he _ => ?_) h
  rw [injective_map_middle f hf uP u hK hA hKA hsurj x₀ he]
  exact ⟨rfl, rfl⟩

include hlocX hf hK hA hband hKc in
omit [T2Space P] [LocallyPathConnectedSpace P] in
/-- The map of the pieces off the middles is surjective. -/
private theorem surjective_map_off {x₀ : P} (hx₀ : x₀ ∈ Kᶜ) :
    Surjective (Piece.map (x₀ := x₀) f
      (show MapsTo f (uP.twoSidedCut hK).surfaceᶜ (u.twoSidedCut hA).surfaceᶜ from hKc)) :=
  (uP.twoSidedCut hK).surjective_map_compl (u.twoSidedCut hA) f hlocX
    (bijective_map_pathClasses f hf) hKA hKc
    (fun e => .inl ⟨TwoSidedCut.map_side _ _ f hKA hKc (fun s t => hband s _) _ e,
      TwoSidedCut.map_side _ _ f hKA hKc (fun s t => hband s _) _ e⟩)
    (fun z hz => by
      obtain ⟨s⟩ := (inferInstance : Nonempty K)
      exact ⟨s, s.2, (isPathConnected_iff_pathConnectedSpace.2 ‹_›).joinedIn _ (hKA s.2) z hz⟩) hx₀

include hlocP hlocX hf hK hA hKc hcore hband hsurj in
/-- **What is left off corresponding bands is path connected together.** -/
theorem isPathConnected_core_iff_of_map : IsPathConnected uP.core ↔ IsPathConnected u.core := by
  obtain ⟨s⟩ := (inferInstance : Nonempty K)
  have hx₀ : uP.band (s, ⟨1, by norm_num⟩) ∈ uP.core := (uP.band_mem_core_iff _).2 (by simp)
  set x₀ := uP.band (s, ⟨1, by norm_num⟩)
  have hx₀' := uP.core_subset_compl hx₀
  constructor
  · intro h
    refine ⟨f x₀, hcore hx₀, fun {z} hz => ?_⟩
    obtain ⟨r⟩ := PathConnectedSpace.joined (f x₀) z
    obtain ⟨v, hv⟩ := surjective_map_off hlocX f hf uP u hK hA hKA hKc hband hx₀'
      (Piece.of (W := (u.twoSidedCut hA).surfaceᶜ) (u.core_subset_compl hz) (qmk r))
    obtain ⟨y, hy, q, rfl⟩ := v.exists_of
    obtain ⟨η, hη, -⟩ := Piece.of_eq_of_iff.1 (hv : Piece.of _ (q.map f) = _)
    have hy' : JoinedIn Kᶜ x₀ y := by
      have hpush : Continuous fun t : I => uP.slide pushOut (t, y) :=
        uP.continuousOn_slide_pushOut.comp_continuous (f := fun t : I => (t, y)) (by fun_prop)
          fun _ => ⟨mem_univ _, hy⟩
      have hmem : ∀ t, uP.slide pushOut (t, y) ∈ Kᶜ := fun t => by
        intro hmem
        by_cases hr : y ∈ range uP.band
        · obtain ⟨b, rfl⟩ := hr
          rw [slide_band] at hmem
          have h0 := (uP.band_mem_iff_mem _).1 hmem
          have hb : (b.2 : ℝ) ≠ 0 := fun h0 => hy ((uP.band_mem_iff_mem b).2 h0)
          rw [coe_moveHeight (pushOut_mem b.2.2)] at h0
          unfold pushOut at h0
          split_ifs at h0 with hpos
          · rcases t.2.1.eq_or_lt with ht | ht
            · rw [← ht] at h0
              linarith
            · nlinarith [mul_nonneg (sub_nonneg.2 t.2.2) hpos.le,
                mul_le_mul_of_nonneg_left (le_max_right (b.2 : ℝ) 1) t.2.1]
          · have hneg : (b.2 : ℝ) < 0 := lt_of_le_of_ne (not_lt.1 hpos) hb
            rcases t.2.1.eq_or_lt with ht | ht
            · rw [← ht] at h0
              linarith
            · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 t.2.2) hneg.le,
                mul_le_mul_of_nonneg_left (min_le_right (b.2 : ℝ) (-1)) t.2.1]
        · rw [uP.slide_of_notMem _ _ hr] at hmem
          exact hy hmem
      exact ((h.joinedIn x₀ hx₀ _ (uP.slide_pushOut_one_mem_core y)).mono uP.core_subset_compl).trans
        (JoinedIn.symm ⟨⟨⟨_, hpush⟩, uP.slide_zero _ y, rfl⟩, hmem⟩)
    obtain ⟨ζ, hζ⟩ := ((hy'.map f.continuous).mono hKc.image_subset).trans ⟨η, hη⟩
    obtain ⟨ζ', hζ', -⟩ := u.exists_path_core (hcore hx₀) hz ζ hζ
    exact ⟨ζ', hζ'⟩
  · intro h
    refine ⟨x₀, hx₀, fun {y} hy => ?_⟩
    have hη := h.joinedIn (f x₀) (hcore hx₀) (f y) (hcore hy)
    obtain ⟨q, hq⟩ := (bijective_map_pathClasses f hf x₀ y).2 (qmk hη.somePath)
    have := injective_map_off hlocP hlocX f hf uP u hK hA hKA hKc hband hsurj x₀
      (a₁ := Piece.of hx₀' (Path.Homotopic.Quotient.refl x₀))
      (a₂ := Piece.of (uP.core_subset_compl hy) q) (by
        refine Piece.of_eq_of_iff.2
          ⟨hη.somePath, fun t => u.core_subset_compl (hη.somePath_mem t), ?_⟩
        rw [show q.map f = _ from hq]
        exact (Path.Homotopic.Quotient.refl_trans _).symm)
    obtain ⟨η, hη', -⟩ := Piece.of_eq_of_iff.1 this
    obtain ⟨η', hη'', -⟩ := uP.exists_path_core hx₀ hy η hη'
    exact ⟨η', hη''⟩

omit [PathConnectedSpace A] in
include hlocP hlocX hf hK hA hKc hband hsurj in
/-- **What is left off corresponding bands has the same group**, the middles being injective on
fundamental groups. -/
theorem bijective_map_core_of_map
    (hniceP : ∀ x : P, ∀ O ∈ 𝓝 x,
      ∃ N : Set P, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (hniceX : ∀ x : X, ∀ O ∈ 𝓝 x,
      ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (hKinj : IsPi1Injective K) (hAinj : IsPi1Injective A) (x : uP.core) :
    Bijective (FundamentalGroup.map
      (⟨hcore.restrict f uP.core u.core, f.continuous.restrict hcore⟩ : C(uP.core, u.core)) x) := by
  let g : C(uP.core, u.core) := ⟨hcore.restrict f uP.core u.core, f.continuous.restrict hcore⟩
  let ιP : C(uP.core, P) := ⟨Subtype.val, continuous_subtype_val⟩
  let ιX : C(u.core, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hsq : ∀ γ : Quotient x x, (γ.map g).map ιX = (γ.map ιP).map f := fun γ => by
    induction γ using Path.Homotopic.Quotient.ind with | mk γ => rfl
  refine ⟨fun γ γ' e => uP.injective_map_core hniceP hKinj x x
    ((bijective_map_pathClasses f hf _ _).1 ?_), fun l => ?_⟩
  · show (Path.Homotopic.Quotient.map γ ιP).map f = (Path.Homotopic.Quotient.map γ' ιP).map f
    rw [← hsq, ← hsq]
    exact congrArg (fun r => Path.Homotopic.Quotient.map r ιX) e
  induction l using Path.Homotopic.Quotient.ind with | mk l => ?_
  obtain ⟨m, hm⟩ := (bijective_map_pathClasses f hf (x : P) x).2
    (qmk (l.map continuous_subtype_val))
  have hx : (x : P) ∈ (uP.twoSidedCut hK).surfaceᶜ := uP.core_subset_compl x.2
  have := injective_map_off hlocP hlocX f hf uP u hK hA hKA hKc hband hsurj x
    (a₁ := Piece.of hx (Path.Homotopic.Quotient.refl _)) (a₂ := Piece.of hx m) (by
      refine Piece.of_eq_of_iff.2
        ⟨l.map continuous_subtype_val, fun t => u.core_subset_compl (l t).2, ?_⟩
      rw [show m.map f = _ from hm]
      exact (Path.Homotopic.Quotient.refl_trans _).symm)
  obtain ⟨η, hη, hmη⟩ := Piece.of_eq_of_iff.1 this
  rw [Path.Homotopic.Quotient.refl_trans] at hmη
  obtain ⟨η', hη', hhom⟩ := uP.exists_path_core x.2 x.2 η hη
  let β : Path x x := ⟨⟨fun t => ⟨η' t, hη' t⟩, η'.continuous.subtype_mk _⟩,
    Subtype.ext η'.source, Subtype.ext η'.target⟩
  refine ⟨FundamentalGroup.fromPath (qmk β), u.injective_map_core hniceX hAinj _ _ ?_⟩
  show (Path.Homotopic.Quotient.map (qmk β) g).map ιX = qmk (l.map continuous_subtype_val)
  rw [hsq, ← show m.map f = qmk (l.map continuous_subtype_val) from hm, hmη,
    Path.Homotopic.Quotient.eq.2 hhom]
  rfl

end Canon.SurfaceBand

end
