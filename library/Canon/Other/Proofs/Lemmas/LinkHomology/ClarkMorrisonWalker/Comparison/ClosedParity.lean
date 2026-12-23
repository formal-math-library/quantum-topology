import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FilledRenaming
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Puncture

/-!
# Closed regions of even weight vanish

Modulo the neck relations, two dots on a sphere give zero, by cutting the sphere between them, so
every even number of dots does, and a handle is twice a dot. Hence a surface with a closed region
whose genus and number of dots have an even sum is zero.

## Main definitions

* `ClarkMorrisonWalker.DisorientedSurface.withClosed`.

## Main results

* `ClarkMorrisonWalker.ofSurface_eq_zero_of_closed`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open BarNatan ComponentData Sum CategoryTheory

variable {S T : DisorientedSmoothing} {R : Type} [CommRing R] {ω : Rˣ}
  {rels : Set (DisorientedPicture R)}

namespace DisorientedSurface

/-- A surface with a further closed region of genus `g` with `d` dots. -/
def withClosed (Y : DisorientedSurface S T) (g d : ℕ) : DisorientedSurface S T where
  Seam := Y.Seam
  seamOf := Y.seamOf
  card_ends_le := Y.card_ends_le
  card_entries_eq := Y.card_entries_eq
  regions := ⟨∅, 8 - 8 * (g : ℤ), d⟩ ::ₘ Y.regions
  countP_eq_one a := by
    rw [Multiset.countP_cons_of_neg]
    · exact Y.countP_eq_one a
    · simp
  isRegion p hp := by
    rcases Multiset.mem_cons.1 hp with rfl | hp
    · refine ⟨fun x hx => absurd hx (by simp [regionSides]), g, ?_⟩
      simp [regionSides]
      ring
    · exact Y.isRegion p hp

/-- Seams renamed to themselves. -/
theorem map_renameSeams_refl {Z : Type} [DecidableEq Z]
    (F : Multiset (ComponentData (SurfaceAtom S T Z))) :
    F.map (ComponentData.map (renameSeams (Equiv.refl Z))) = F := by
  have : renameSeams (S := S) (T := T) (Equiv.refl Z) = id := by
    funext x; rcases x with x | x | x <;> rfl
  rw [this]
  simp [ComponentData.map_id]

/-- Surfaces with the same seams and regions are homeomorphic. -/
theorem isHomeomorphic_of_regions {Y H : DisorientedSurface S T} (e : Y.Seam ≃ H.Seam)
    (he : ∀ m, e (Y.seamOf m) = H.seamOf m) {F : Multiset (ComponentData (SurfaceAtom S T Y.Seam))}
    (hY : Y.regions = F) (hH : H.regions = F.map (ComponentData.map (renameSeams e))) :
    Y.IsHomeomorphic H :=
  ⟨e, he, by rw [hY, hH]⟩

variable (Y : DisorientedSurface S T) {K : Type} [Fintype K] [DecidableEq K]
  (Z : Multiset (ComponentData K))
  (hZ : ∀ c, Z.countP (fun p => c ∈ p.boundary) = 1)
  (hZ' : ∀ p ∈ Z, ∃ g : ℕ, p.degree = 4 * (2 - 2 * (g : ℤ) - p.boundary.card))

/-- A surface beside regions that only have new circles at the top. -/
def withBirths : DisorientedSurface S
    (DisorientedSmoothing.disjointUnion T (DisorientedSmoothing.ofCircles K)) where
  Seam := Y.Seam
  seamOf := Y.addedSeam
  card_ends_le := Y.card_addedSeam_le
  card_entries_eq := Y.card_addedSeam_eq
  regions := Y.regions.map (ComponentData.map oldAtom) +
    Z.map (ComponentData.map (inr ∘ inl ∘ inr))
  countP_eq_one a := by
    have hinj : Function.Injective (oldAtom (S := S) (T := T) (K := K) (Z := Y.Seam)) :=
      Function.injective_id.sumMap (inl_injective.sumMap Function.injective_id)
    have hnew : Function.Injective (inr ∘ inl ∘ inr : K → SurfaceAtom S
        (DisorientedSmoothing.disjointUnion T (DisorientedSmoothing.ofCircles K)) Y.Seam) :=
      inr_injective.comp (inl_injective.comp inr_injective)
    rw [Multiset.countP_add]
    rcases a with a | (a | c) | a
    on_goal 3 =>
      rw [countP_map_of_iff (inr ∘ inl ∘ inr) (c := inr (inl (inr c))) (d := c)
          fun x => hnew.eq_iff,
        countP_map_eq_zero oldAtom (fun x => by rcases x with x | x | x <;> simp [oldAtom]), hZ]
    all_goals
      rw [countP_map_eq_zero (inr ∘ inl ∘ inr) fun x => by simp, add_zero]
      first
      | exact (countP_map_of_iff oldAtom (d := inl a) (fun x => hinj.eq_iff' rfl) _).trans
          (Y.countP_eq_one _)
      | exact (countP_map_of_iff oldAtom (d := inr (inl a)) (fun x => hinj.eq_iff' rfl) _).trans
          (Y.countP_eq_one _)
      | exact (countP_map_of_iff oldAtom (d := inr (inr a)) (fun x => hinj.eq_iff' rfl) _).trans
          (Y.countP_eq_one _)
  isRegion p hp := by
    classical
    rcases Multiset.mem_add.1 hp with hp | hp <;> obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    · exact (Y.isRegion q hq).map (S' := S)
        (T' := DisorientedSmoothing.disjointUnion T (DisorientedSmoothing.ofCircles K))
        (k := Prod.map (Sum.map id inl) id)
        (Function.injective_id.sumMap (inl_injective.sumMap Function.injective_id))
        ((Function.injective_id.sumMap inl_injective).prodMap Function.injective_id)
        (fun x => by rcases x with ⟨m | m, b⟩ <;> rfl)
        (fun x => by rcases x with ⟨m | m, b⟩ <;> simp [boundaryInterval])
        fun y _ _ => by
          rcases y with ⟨m | (m | m), b⟩
          exacts [⟨(inl m, b), rfl⟩, ⟨(inr m, b), rfl⟩, m.elim]
    · obtain ⟨g, hg⟩ := hZ' q hq
      refine ⟨fun x hx => absurd hx (by simp [regionSides, sideAtom]), g, ?_⟩
      have hc : ∀ (o : S.Mark ⊕ (T.Mark ⊕ Empty) → Y.Seam) (c : K),
          boundaryCurve o (inr (inl (inr c)) : SurfaceAtom S (DisorientedSmoothing.disjointUnion T
            (DisorientedSmoothing.ofCircles K)) Y.Seam) = {inr (inl (inr c))} := by
        intro o c
        ext a
        simp only [boundaryCurve, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        refine ⟨fun h => ?_, fun h => h ▸ .refl _⟩
        have key : ∀ u v : SurfaceAtom S (DisorientedSmoothing.disjointUnion T
            (DisorientedSmoothing.ofCircles K)) Y.Seam, Relation.EqvGen (IntervalStep o) u v →
            (u = inr (inl (inr c)) ↔ v = inr (inl (inr c))) := by
          intro u v huv
          induction huv with
          | rel u v h => obtain ⟨y, rfl, rfl⟩ := h; simp [sideAtom]
          | refl => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
        exact (key _ _ h).1 rfl
      rw [ComponentData.map_degree, ComponentData.map_boundary, Finset.image_image,
        Finset.card_image_of_injective _ fun c c' h => ?_]
      · simpa [regionSides, sideAtom] using hg
      · simpa [hc] using h

/-- Births under a glued picture leave the closed regions that both make. -/
theorem isHomeomorphic_withBirths_stack
    (P : DisorientedSurface (DisorientedSmoothing.ofCircles K) DisorientedSmoothing.empty)
    [IsEmpty P.Seam] {F : Multiset (ComponentData K)}
    (hP : P.regions = F.map (ComponentData.map inl)) {H : DisorientedSurface S T}
    (e : Y.Seam ≃ H.Seam) (he : ∀ m, e (Y.seamOf m) = H.seamOf m)
    (hreg : H.regions = Y.regions.map (ComponentData.map (renameSeams e)) +
      (amalgamate (Z + F)).map fun p => ⟨∅, p.degree, p.dots⟩) :
    ((withBirths Y Z hZ hZ').stack (insertPicture T P)).IsHomeomorphic H := by
  classical
  let k : (withBirths Y Z hZ hZ').Seam ⊕ P.Seam ≃ H.Seam := (Equiv.sumEmpty Y.Seam P.Seam).trans e
  refine isHomeomorphic_stack_insertPicture H k (fun a b ⟨m, _⟩ => m.elim)
    (fun z => ⟨k.symm z, k.apply_symm_apply z⟩) (fun a b h => k.injective h ▸ .refl a)
    (fun m => he (inl m)) (fun m => he (inr m)) ?_
  have hlow : ((withBirths Y Z hZ hZ').regions.map (ComponentData.map (lowerPiece k))) =
      (Y.regions.map (ComponentData.map (renameSeams e))).map (ComponentData.map inl) +
        Z.map (ComponentData.map inr) := by
    refine (Multiset.map_add _ _ _).trans (congrArg₂ (· + ·)
      (Eq.trans ?_ (Multiset.map_map _ _ _).symm) ?_) <;>
      refine map_map_congr fun p => (ComponentData.map_map _ _ _).trans ?_
    · refine Eq.trans ?_ (ComponentData.map_map _ _ _).symm
      refine congrArg (fun g => ComponentData.map g p) (funext fun x => ?_)
      rcases x with x | x | x <;> rfl
    · rfl
  have hup : P.regions.map (ComponentData.map (upperPiece k)) =
      F.map (ComponentData.map (inr : K → SurfaceAtom S T H.Seam ⊕ K)) := by
    rw [hP, Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ => ?_
    exact (ComponentData.map_map _ _ _).trans rfl
  refine Eq.trans (congrArg (fun X => (amalgamate X).map (comap inl))
    (congrArg₂ (· + ·) hlow hup)) ?_
  rw [add_assoc, ← Multiset.map_add, amalgamate_add_of_separate,
    amalgamate_map inr_injective, hreg, Multiset.map_add, Multiset.map_map, Multiset.map_map,
    Multiset.map_map]
  · refine congrArg₂ (· + ·) (Multiset.map_congr rfl fun p _ => ?_)
      (Multiset.map_congr rfl fun p _ => ?_)
    · exact ComponentData.ext (by ext x; simp) rfl rfl
    · exact ComponentData.ext (by ext x; simp) rfl rfl
  · intro p hp a ha
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    rw [Multiset.countP_add, countP_map_of_iff inl (d := x) fun y => inl_injective.eq_iff,
      countP_map_eq_zero inr (fun y => by simp), add_zero]
    refine le_of_eq ?_
    have hinj : Function.Injective (renameSeams (S := S) (T := T) e) := Function.injective_id.sumMap
      (Function.injective_id.sumMap (e.injective.prodMap Function.injective_id))
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    rw [countP_map_of_iff (renameSeams e) (d := y) fun z => hinj.eq_iff]
    exact Y.countP_eq_one y

end DisorientedSurface

open DisorientedSurface LocalPictures DottedDescent

/-- The pictures of the neck relation, on the two circles. -/
theorem regions_neckPictures (b : Bool) :
    (twoCircles true).regions = ({⟨{true, false}, 0, 0⟩} : Multiset (ComponentData Bool)).map
      (ComponentData.map inl) ∧
    (dottedPair b).regions = ({⟨{true}, 4, if b then 1 else 0⟩,
      ⟨{false}, 4, if b then 0 else 1⟩} : Multiset (ComponentData Bool)).map
        (ComponentData.map inl) := by
  refine ⟨regions_twoCircles_true.trans (by simp [ComponentData.map]), ?_⟩
  show (twoCircles false).regions.map _ = _
  rw [regions_twoCircles_false]
  cases b <;> rfl

variable (hrels : dottedNeckRelations R ω ⊆ rels) (Y : DisorientedSurface S T)
include hrels

/-- A tube under births is the two dotted pairs of discs under them. -/
theorem ofSurface_births_neck {Z : Multiset (ComponentData Bool)}
    (hZ : ∀ c, Z.countP (fun p => c ∈ p.boundary) = 1)
    (hZ' : ∀ p ∈ Z, ∃ g : ℕ, p.degree = 4 * (2 - 2 * (g : ℤ) - p.boundary.card))
    {H H₁ H₂ : DisorientedSurface S T} (e : Y.Seam ≃ H.Seam) (e₁ : Y.Seam ≃ H₁.Seam)
    (e₂ : Y.Seam ≃ H₂.Seam) (he : ∀ m, e (Y.seamOf m) = H.seamOf m)
    (he₁ : ∀ m, e₁ (Y.seamOf m) = H₁.seamOf m) (he₂ : ∀ m, e₂ (Y.seamOf m) = H₂.seamOf m)
    (h : H.regions = Y.regions.map (ComponentData.map (renameSeams e)) +
      (amalgamate (Z + {⟨{true, false}, 0, 0⟩})).map fun p => ⟨∅, p.degree, p.dots⟩)
    (h₁ : H₁.regions = Y.regions.map (ComponentData.map (renameSeams e₁)) +
      (amalgamate (Z + {⟨{true}, 4, 1⟩, ⟨{false}, 4, 0⟩})).map fun p => ⟨∅, p.degree, p.dots⟩)
    (h₂ : H₂.regions = Y.regions.map (ComponentData.map (renameSeams e₂)) +
      (amalgamate (Z + {⟨{true}, 4, 0⟩, ⟨{false}, 4, 1⟩})).map fun p => ⟨∅, p.degree, p.dots⟩) :
    (DisorientedLocalCob.ofSurface H :
      (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
      DisorientedLocalCob.ofSurface H₁ + DisorientedLocalCob.ofSurface H₂ := by
  have : IsEmpty (twoCircles true).Seam := inferInstanceAs (IsEmpty Empty)
  have : ∀ b, IsEmpty (dottedPair b).Seam := fun _ => inferInstanceAs (IsEmpty Empty)
  have hn := ofSurface_insertPicture_sub_sub_eq_zero (rels := rels) T
    (Q := twoCircles true) (Q' := dottedPair true) (Q'' := dottedPair false)
    (hrels (by simp [dottedNeckRelations]))
  rw [sub_sub, sub_eq_zero] at hn
  rw [ofSurface_eq_comp (isHomeomorphic_withBirths_stack Y Z hZ hZ' (twoCircles true)
      (regions_neckPictures true).1 e he h), hn, Preadditive.comp_add,
    ← ofSurface_eq_comp (isHomeomorphic_withBirths_stack Y Z hZ hZ' (dottedPair true)
      (regions_neckPictures true).2 e₁ he₁ h₁),
    ← ofSurface_eq_comp (isHomeomorphic_withBirths_stack Y Z hZ hZ' (dottedPair false)
      (regions_neckPictures false).2 e₂ he₂ h₂)]

/-- A sphere cut between `a` and `b` dots. -/
theorem ofSurface_withClosed_add (a b : ℕ) :
    (DisorientedLocalCob.ofSurface (withClosed Y 0 (a + b)) :
      (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
      DisorientedLocalCob.ofSurface (withClosed (withClosed Y 0 (a + 1)) 0 b) +
        DisorientedLocalCob.ofSurface (withClosed (withClosed Y 0 a) 0 (b + 1)) := by
  refine ofSurface_births_neck hrels Y (Z := {⟨{true}, 4, a⟩, ⟨{false}, 4, b⟩})
    (fun c => by cases c <;> simp [← Multiset.cons_zero]) (fun p hp => ⟨0, ?_⟩)
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    ?_ ?_ ?_
  · simp at hp
    rcases hp with rfl | rfl <;> simp
  all_goals
    refine Eq.trans ?_ (congrArg (· + _) (map_renameSeams_refl Y.regions).symm)
    simp [withClosed, amalgamate, insertComponent, meets_iff,
      Multiset.filter_singleton, add_comm, add_left_comm,
      ← Multiset.singleton_add]
    first
    | rfl
    | exact add_assoc _ _ _

/-- A handle on a closed region is twice a dot. -/
theorem ofSurface_withClosed_succ (g d : ℕ) :
    (DisorientedLocalCob.ofSurface (withClosed Y (g + 1) d) :
      (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
      DisorientedLocalCob.ofSurface (withClosed Y g (d + 1)) +
        DisorientedLocalCob.ofSurface (withClosed Y g (d + 1)) := by
  refine ofSurface_births_neck hrels Y (Z := {⟨{true, false}, -8 * (g : ℤ), d⟩})
    (fun c => by cases c <;> simp [← Multiset.cons_zero]) (fun p hp => ⟨g, ?_⟩)
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    ?_ ?_ ?_
  · obtain rfl := Multiset.mem_singleton.1 hp
    simp
    ring
  all_goals
    refine Eq.trans ?_ (congrArg (· + _) (map_renameSeams_refl Y.regions).symm)
    simp [withClosed, amalgamate, insertComponent, meets_iff,
      Multiset.filter_singleton, add_comm, add_left_comm,
      ← Multiset.singleton_add]
    refine congrArg₂ (· + ·) rfl (congrArg Singleton.singleton (ComponentData.ext rfl ?_ rfl))
    ring

/-- Two dots on a sphere, and with them any even number, give zero. -/
theorem ofSurface_withClosed_even : ∀ (n : ℕ) (Y : DisorientedSurface S T),
    (DisorientedLocalCob.ofSurface (withClosed Y 0 (2 * n)) :
      (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) = 0 := by
  have hswap : ∀ (Y : DisorientedSurface S T) (d d' : ℕ),
      (DisorientedLocalCob.ofSurface (withClosed (withClosed Y 0 d) 0 d') :
        (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
        DisorientedLocalCob.ofSurface (withClosed (withClosed Y 0 d') 0 d) := fun Y d d' =>
    ofSurface_congr (isHomeomorphic_of_regions (Equiv.refl Y.Seam) (fun _ => rfl) rfl
      ((Multiset.cons_swap _ _ _).trans (map_renameSeams_refl _).symm))
  have hone : ∀ Y : DisorientedSurface S T,
      (DisorientedLocalCob.ofSurface (withClosed Y 0 1) :
        (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
        DisorientedLocalCob.ofSurface Y := fun Y =>
    ofSurface_dottedSphere hrels (Equiv.refl Y.Seam) (fun _ => rfl)
      (congrArg _ (map_renameSeams_refl Y.regions).symm)
  have htwo : ∀ Y : DisorientedSurface S T,
      (DisorientedLocalCob.ofSurface (withClosed Y 0 2) :
        (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) = 0 := by
    intro Y
    have h := ofSurface_withClosed_add hrels Y 1 1
    rw [hone, hswap, hone] at h
    simpa using h
  intro n
  induction n with
  | zero =>
    exact fun Y => ofSurface_sphere hrels (Equiv.refl Y.Seam) (fun _ => rfl)
      (congrArg _ (map_renameSeams_refl Y.regions).symm)
  | succ n ih =>
    intro Y
    rw [show 2 * (n + 1) = 2 + 2 * n by ring, ofSurface_withClosed_add hrels Y 2 (2 * n), ih,
      hswap, htwo, add_zero]

/-- A further closed region with even genus plus dots gives zero. -/
theorem ofSurface_withClosed_eq_zero (g d : ℕ) (h : Even (g + d)) :
    (DisorientedLocalCob.ofSurface (withClosed Y g d) :
      (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) = 0 := by
  induction g generalizing d with
  | zero =>
    obtain ⟨n, hn⟩ := h
    obtain rfl : d = 2 * n := by omega
    exact ofSurface_withClosed_even hrels n Y
  | succ g ih =>
    rw [ofSurface_withClosed_succ hrels, ih (d + 1) (by rwa [← Nat.succ_add_eq_add_succ]),
      add_zero]

omit Y in
/-- **Closed regions of even weight**: a surface with a closed region of genus `g` with `d` dots
is zero if `g + d` is even. -/
theorem ofSurface_eq_zero_of_closed {H : DisorientedSurface S T} {g d : ℕ}
    (hp : (⟨∅, 8 - 8 * (g : ℤ), d⟩ : ComponentData (SurfaceAtom S T H.Seam)) ∈ H.regions)
    (h : Even (g + d)) :
    (DisorientedLocalCob.ofSurface H :
      (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) = 0 := by
  obtain ⟨F, hF⟩ := Multiset.exists_cons_of_mem hp
  let Y : DisorientedSurface S T := { H with
    regions := F
    countP_eq_one := fun a => by
      have := H.countP_eq_one a
      rw [hF] at this
      rw [Multiset.countP_cons_of_neg _ (by simp)] at this
      exact this
    isRegion := fun q hq => H.isRegion q (hF ▸ Multiset.mem_cons_of_mem hq) }
  refine (ofSurface_congr (isHomeomorphic_of_regions (Y := H) (H := withClosed Y g d)
    (Equiv.refl _) (fun _ => rfl) hF ?_)).trans (ofSurface_withClosed_eq_zero hrels Y g d h)
  exact (map_renameSeams_refl _).symm

end Canon.ClarkMorrisonWalker

end
