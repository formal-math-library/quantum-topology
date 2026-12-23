/-
Saddles between disoriented tangles with four end points.
-/
import Canon.Models.FurtherTheory.ClarkMorrisonWalker.TangleCobordisms
import Mathlib.Data.Fintype.Perm

/-!
# Saddles between tangles with four end points

Two arcs join two points to two others in two ways, and a saddle leads from one way to the other.
The saddle and its reverse compose to a tube between two strips, which by neck cutting is the sum
of the two ways of putting a dot on one strip.

## Main definitions and results

* `FurtherTheory.saddle`, `FurtherTheory.saddle_comp_saddle`.
-/

noncomputable section

namespace FurtherTheory

open CategoryTheory ClarkMorrisonWalker ClarkMorrisonWalker.DisorientedSurface Sum Function

variable {I O : Type}

/-- Arcs without marks from the points of `I` to those of `O`. -/
def arcs (σ : I ≃ O) : DisorientedTangle I O where
  Circle := PEmpty
  Source := PEmpty
  Sink := PEmpty
  interval := (Equiv.emptySum _ I).trans (σ.trans (Equiv.emptySum _ O).symm)

variable {S T U : DisorientedTangle I O}

/-- A glued surface without seams is recognised by its regions. -/
theorem comp_isHomeomorphic_of [Finite I] [Finite O] {f : TangleSurface S T} {g : TangleSurface T U}
    {M : TangleSurface S U} [IsEmpty f.Seam] [IsEmpty g.Seam] [IsEmpty M.Seam]
    (ρ : f.Region ⊕ g.Region → M.Region) (back : M.Region → f.Region ⊕ g.Region)
    (hρ : ∀ a b, f.RegionJoined g a b → ρ a = ρ b) (hb : ∀ r, ρ (back r) = r)
    (hq : ∀ x, Quot.mk (f.RegionJoined g) (back (ρ x)) = Quot.mk _ x)
    (hl : ∀ c, ρ (inl (f.regionOf (inl c))) = M.regionOf (inl c))
    (hu : ∀ c, ρ (inr (g.regionOf (inr (inl c)))) = M.regionOf (inr (inl c)))
    (hp : ∀ p, ρ (inl (f.regionOf (inr (inr (inr p))))) = M.regionOf (inr (inr (inr p))))
    (he : ∀ r, M.euler r = fiberSum (Sum.elim f.euler g.euler) ρ r -
      fiberSum (fun _ => (1 : ℤ))
        (fun x => ρ (inl (f.regionOf (inr (inr (T.startOn (f.seamOf ∘ inr) x)))))) r)
    (hd : ∀ r, M.dots r = fiberSum (Sum.elim f.dots g.dots) ρ r) :
    (f.comp g).IsHomeomorphic M := by
  have : IsEmpty (f.comp g).Seam := ⟨by rintro ⟨z | z⟩ <;> exact isEmptyElim z⟩
  let eR : Quot (f.RegionJoined g) ≃ M.Region :=
    { toFun := Quot.lift ρ hρ
      invFun := fun r => Quot.mk _ (back r)
      left_inv := Quot.ind hq
      right_inv := hb }
  refine ⟨Equiv.equivOfIsEmpty _ _, eR, fun m => isEmptyElim ((f.comp g).seamOf m), ?_, fun C => ?_,
    fun C => ?_⟩
  · rintro (c | c | ⟨z, b⟩ | p)
    exacts [hl c, hu c, isEmptyElim (α := (f.comp g).Seam) z, hp p]
  · refine (he _).trans (congrArg₂ (· - ·) ?_ ?_)
    · exact fiberSum_read eR (Sum.elim f.euler g.euler) ρ (Quot.mk _) (fun _ => rfl) C
    · exact fiberSum_read eR (fun _ => (1 : ℤ)) _ (f.middleRegion g) (fun _ => rfl) C
  · exact (hd _).trans (fiberSum_read eR (Sum.elim f.dots g.dots) ρ (Quot.mk _) (fun _ => rfl) C)

instance isEmpty_mark_arcs (σ τ : I ≃ O) : IsEmpty ((arcs σ).Mark ⊕ (arcs τ).Mark) :=
  inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty)))

/-- The strips over the ends of an arc at either end are joined by it. -/
theorem tangleStep_arcs (σ τ : I ≃ O) (i : I) :
    TangleStep (S := arcs σ) (T := arcs τ) (Z := PEmpty) isEmptyElim
        (inr (inr (inr (inl i)))) (inr (inr (inr (inr (σ i))))) ∧
      TangleStep (S := arcs σ) (T := arcs τ) (Z := PEmpty) isEmptyElim
        (inr (inr (inr (inl i)))) (inr (inr (inr (inr (τ i))))) :=
  ⟨.inl ⟨inr i, rfl, rfl⟩, .inr ⟨inr i, rfl, rfl⟩⟩

/-- The strips and arcs around a saddle make one curve. -/
theorem natCard_saddle {σ τ : Bool ≃ Bool} (h : σ ≠ τ) : Nat.card (TangleCurve (S := arcs σ)
    (T := arcs τ) (Z := PEmpty) isEmptyElim (fun _ => ()) ()) = 1 := by
  have hb : ∀ σ τ : Bool ≃ Bool, σ ≠ τ → (∀ o, o = σ true ∨ o = τ true) ∧ σ false = τ true := by
    decide
  let mk : TanglePiece (arcs σ) (arcs τ) PEmpty → TangleCurve (S := arcs σ) (T := arcs τ)
    (Z := PEmpty) isEmptyElim (fun _ => ()) () := fun p => Quot.mk _ ⟨p, rfl⟩
  have h₁ : ∀ i, mk (inr (inr (inr (inl i)))) = mk (inr (inr (inr (inr (σ i))))) := fun i =>
    Quot.sound (tangleStep_arcs σ τ i).1
  have h₂ : ∀ i, mk (inr (inr (inr (inl i)))) = mk (inr (inr (inr (inr (τ i))))) := fun i =>
    Quot.sound (tangleStep_arcs σ τ i).2
  have key : ∀ o, mk (inr (inr (inr (inr o)))) = mk (inr (inr (inr (inl true)))) := fun o => by
    rcases (hb σ τ h).1 o with rfl | rfl
    exacts [(h₁ true).symm, (h₂ true).symm]
  refine Nat.card_eq_one_iff_exists.2 ⟨mk (inr (inr (inr (inl true)))), ?_⟩
  rintro ⟨⟨c | c | ⟨z, b⟩ | i | o, -⟩⟩
  exacts [c.elim, c.elim, z.elim, (h₁ i).trans (key _), key o]

/-- The **saddle** between the two ways of joining two points to two others. -/
def saddle {σ τ : Bool ≃ Bool} (h : σ ≠ τ) : TangleSurface (arcs σ) (arcs τ) where
  Seam := PEmpty
  Region := Unit
  seamOf := isEmptyElim
  regionOf _ := ()
  regionOf_step _ _ _ := rfl
  euler _ := 1
  dots _ := 0
  seam_ends z := z.elim
  exists_genus _ := ⟨0, by rw [natCard_saddle h]; norm_num⟩

/-- A surface between tangles with other dots. -/
def TangleSurface.withDots (Y : TangleSurface S T) (d : Y.Region → ℕ) : TangleSurface S T :=
  { Y with dots := d }

variable (σ : I ≃ O) [Finite I]

/-- The region of a piece of boundary of the strips over arcs, each with a hole. -/
def holedRegionOf : TanglePiece (arcs σ) ((arcs σ).beside (.ofCircles I)) PEmpty → I
  | inl c => c.elim
  | inr (inl (inl c)) => c.elim
  | inr (inl (inr i)) => i
  | inr (inr (inl z)) => z.1.elim
  | inr (inr (inr p)) => p.elim id σ.symm

instance isEmpty_mark_holed :
    IsEmpty ((arcs σ).Mark ⊕ ((arcs σ).beside (DisorientedSmoothing.ofCircles I)).Mark) :=
  inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty))))

theorem holedRegionOf_step (p q : TanglePiece (arcs σ) ((arcs σ).beside (.ofCircles I)) PEmpty)
    (h : TangleStep isEmptyElim p q) : holedRegionOf σ p = holedRegionOf σ q := by
  rcases h with ⟨x | i, rfl, rfl⟩ | ⟨⟨x | x, b⟩ | i, rfl, rfl⟩
  · exact x.1.elim
  · exact (σ.symm_apply_apply i).symm
  · exact x.elim
  · exact x.elim
  · exact (σ.symm_apply_apply i).symm

/-- A strip with a hole has two boundary curves. -/
theorem natCard_holed (i : I) : Nat.card (TangleCurve (S := arcs σ)
    (T := (arcs σ).beside (.ofCircles I)) (Z := PEmpty) isEmptyElim (holedRegionOf σ) i) = 2 := by
  let k : TanglePiece (arcs σ) ((arcs σ).beside (.ofCircles I)) PEmpty → Bool :=
    Sum.elim (fun _ => true) (Sum.elim (fun _ => true) fun _ => false)
  let f : TangleCurve (S := arcs σ) (T := (arcs σ).beside (.ofCircles I)) (Z := PEmpty) isEmptyElim
      (holedRegionOf σ) i → Bool :=
    Quot.lift (fun p => k p.1) fun p q h => by
      rcases h with ⟨x, hp, hq⟩ | ⟨x, hp, hq⟩ <;> rw [hp, hq] <;> rfl
  suffices h : Bijective f by rw [Nat.card_eq_of_bijective f h]; simp
  have key : ∀ p : {p // holedRegionOf σ p = i}, k p.1 = false → (Quot.mk _ p : TangleCurve
      (S := arcs σ) (T := (arcs σ).beside (.ofCircles I)) (Z := PEmpty) isEmptyElim
        (holedRegionOf σ) i) = Quot.mk _ ⟨inr (inr (inr (inl i))), rfl⟩ := by
    rintro ⟨c | (c | c) | ⟨z, b⟩ | j | o, hp⟩ hk
    · exact c.elim
    · exact c.elim
    · cases hk
    · exact z.elim
    · obtain rfl : j = i := hp
      rfl
    · obtain rfl : o = σ i := (σ.symm_apply_eq).1 hp
      exact (Quot.sound (.inl ⟨inr i, rfl, rfl⟩)).symm
  constructor
  · rintro ⟨p⟩ ⟨q⟩ h
    replace h : k p.1 = k q.1 := h
    cases hk : k p.1
    · exact (key p hk).trans (key q (h.symm.trans hk)).symm
    · obtain ⟨c | (c | c) | p, hp⟩ := p
      · exact c.elim
      · exact c.elim
      · obtain ⟨d | (d | d) | q, hq⟩ := q
        · exact d.elim
        · exact d.elim
        · obtain rfl : c = i := hp
          obtain rfl : d = c := hq
          rfl
        · cases h
      · cases hk
  · rintro (_ | _)
    exacts [⟨Quot.mk _ ⟨inr (inr (inr (inl i))), rfl⟩, rfl⟩,
      ⟨Quot.mk _ ⟨inr (inl (inr i)), rfl⟩, rfl⟩]

/-- The strips over arcs, each with a hole. -/
def holed : TangleSurface (arcs σ) ((arcs σ).beside (.ofCircles I)) where
  Seam := PEmpty
  Region := I
  seamOf := isEmptyElim
  regionOf := holedRegionOf σ
  regionOf_step := holedRegionOf_step σ
  euler _ := 0
  dots _ := 0
  seam_ends z := z.elim
  exists_genus i := ⟨0, by rw [natCard_holed]; norm_num⟩

/-- A sum over a fibre with one point. -/
theorem fiberSum_injective {α β M : Type*} [AddCommMonoid M] (e : α → M) {φ : α → β}
    (hφ : Injective φ) (a : α) : fiberSum e φ (φ a) = e a := by
  rw [fiberSum, finsum_eq_single _ a fun x hx => if_neg fun h => hx (hφ h), if_pos rfl]

/-- What the strip `i` gets from the strips, holes and discs. -/
theorem fiberSum_strips {ι α M : Type*} [AddCommMonoid M] [Finite ι] [Finite α] {s : ι → α}
    (hs : Injective s) (a c : ι → M) (b : α → M) (i : ι) :
    fiberSum (Sum.elim a (Sum.elim b c)) (Sum.elim s (Sum.elim id s)) (s i) =
      a i + (b (s i) + c i) := by
  rw [fiberSum_elim, fiberSum_elim]
  exact congrArg₂ (· + ·) (fiberSum_injective a hs i)
    (congrArg₂ (· + ·) (fiberSum_injective b injective_id (s i)) (fiberSum_injective c hs i))

/-- A sum over the fibre that is everything. -/
theorem fiberSum_of_forall_eq {α β M : Type*} [AddCommMonoid M] (e : α → M) {φ : α → β} {c : β}
    (h : ∀ a, φ a = c) : fiberSum e φ c = ∑ᶠ a, e a := by
  simp [fiberSum, h]

variable [Finite O]

/-- Dots on the strips over arcs. -/
def stripDots (d : I → ℕ) : (TangleSurface.product (arcs σ)).Region → ℕ :=
  Sum.elim PEmpty.elim (Sum.elim (fun x => x.1.elim) d)

/-- Discs that close the holes of the strips leave the strips with the dots of the discs. -/
theorem holed_comp_discs (d : I → ℕ) :
    ((holed σ).comp ((TangleSurface.product (arcs σ)).insert
      ((LocalPicture.discs I).withDots d))).IsHomeomorphic
        ((TangleSurface.product (arcs σ)).withDots (stripDots σ d)) := by
  have : IsEmpty (holed σ).Seam := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty ((TangleSurface.product (arcs σ)).insert
      ((LocalPicture.discs I).withDots d)).Seam :=
    inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ PEmpty))
  have : IsEmpty ((TangleSurface.product (arcs σ)).withDots (stripDots σ d)).Seam :=
    inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty))
  have hs : Injective fun i : I => (inr (inr i) : (TangleSurface.product (arcs σ)).Region) :=
    inr_injective.comp inr_injective
  refine comp_isHomeomorphic_of (Sum.elim (fun i => inr (inr i)) (Sum.elim id fun i => inr (inr i)))
    (fun r => inr (inl r)) ?_ (fun _ => rfl) ?_ (fun c => c.elim) (fun c => c.elim) ?_ ?_ ?_
  · rintro _ _ (⟨c | i, rfl, rfl⟩ | ⟨⟨m, b⟩ | i | o, rfl, rfl⟩)
    · exact c.elim
    · rfl
    · rcases m with (m | m) | (m | m) <;> exact m.elim
    · rfl
    · rfl
  · have h : ∀ i, Quot.mk ((holed σ).RegionJoined ((TangleSurface.product (arcs σ)).insert
        ((LocalPicture.discs I).withDots d))) (inr (inl (inr (inr i)))) = Quot.mk _ (inl i) :=
      fun i => (Quot.sound (.inr ⟨inr (inl i), rfl, rfl⟩)).symm
    rintro (i | r | i)
    exacts [h i, rfl, (h i).trans (Quot.sound (.inl ⟨inr i, rfl, rfl⟩))]
  · rintro (i | o) <;> rfl
  · rintro (c | x | i)
    · exact c.elim
    · exact x.1.elim
    · refine Eq.trans ?_ (congrArg₂ (· - ·) (fiberSum_strips (s := fun i => inr (inr i)) hs
        (holed σ).euler (fun _ => 1) (TangleSurface.product (arcs σ)).euler i)
          (fiberSum_injective (fun _ => (1 : ℤ)) ?_ (inr i))).symm
      · show (1 : ℤ) = 0 + (1 + 1) - 1
        norm_num
      · rintro (⟨x | x, b⟩ | i) (⟨y | y, b'⟩ | j) h
        all_goals first | exact x.elim | exact y.elim | exact congrArg inr (hs h)
  · rintro (c | x | i)
    · exact c.elim
    · exact x.1.elim
    · refine Eq.trans ?_ (fiberSum_strips (s := fun i => inr (inr i)) hs (holed σ).dots d
        (TangleSurface.product (arcs σ)).dots i).symm
      exact ((zero_add _).trans (zero_add _)).symm

/-- A tube between the holes of two strips is what two saddles make. -/
theorem holed_comp_tube {σ τ : Bool ≃ Bool} (h : σ ≠ τ) :
    ((holed σ).comp ((TangleSurface.product (arcs σ)).insert LocalPicture.tube)).IsHomeomorphic
      ((saddle h).comp (saddle h.symm)) := by
  have : IsEmpty (holed σ).Seam := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty ((TangleSurface.product (arcs σ)).insert LocalPicture.tube).Seam :=
    inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ PEmpty))
  have : IsEmpty ((saddle h).comp (saddle h.symm)).Seam := ⟨by rintro ⟨z | z⟩ <;> exact z.elim⟩
  have hr : ∀ r r' : ((saddle h).comp (saddle h.symm)).Region, r = r' := by
    have h₁ : ∀ r : ((saddle h).comp (saddle h.symm)).Region, r = Quot.mk _ (inl ()) := by
      rintro ⟨r | r⟩
      exacts [rfl, (Quot.sound (.inr ⟨inr (inl true), rfl, rfl⟩)).symm]
    exact fun r r' => (h₁ r).trans (h₁ r').symm
  refine comp_isHomeomorphic_of (fun _ => Quot.mk _ (inl ())) (fun _ => inr (inr ()))
    (fun _ _ _ => rfl) (fun _ => hr _ _) ?_ (fun c => c.elim) (fun c => c.elim) (fun _ => hr _ _)
    (fun r => ?_) fun r => ?_
  · have h₁ : ∀ i, Quot.mk ((holed σ).RegionJoined ((TangleSurface.product (arcs σ)).insert
        LocalPicture.tube)) (inl i) = Quot.mk _ (inr (inr ())) :=
      fun i => Quot.sound (.inl ⟨inr i, rfl, rfl⟩)
    rintro (i | (c | x | i) | r)
    · exact (h₁ i).symm
    · exact c.elim
    · exact x.1.elim
    · exact (h₁ i).symm.trans (Quot.sound (.inr ⟨inr (inl i), rfl, rfl⟩))
    · rfl
  · refine (congrArg₂ (· - ·) (fiberSum_of_forall_eq _ fun _ => hr _ _)
      (fiberSum_of_forall_eq _ fun _ => hr _ _)).trans (Eq.trans ?_ (congrArg₂ (· - ·)
        (fiberSum_of_forall_eq _ fun _ => hr _ _) (fiberSum_of_forall_eq _ fun _ => hr _ _)).symm)
    show (∑ᶠ a : Unit ⊕ Unit, Sum.elim (fun _ => (1 : ℤ)) (fun _ => 1) a) -
        (∑ᶠ _ : PEmpty × Bool ⊕ Bool, (1 : ℤ)) =
      (∑ᶠ a : Bool ⊕ ((PEmpty ⊕ PEmpty × Bool ⊕ Bool) ⊕ Unit), Sum.elim (fun _ => (0 : ℤ))
        (Sum.elim (Sum.elim (fun _ => 0) fun _ => 1) fun _ => 0) a) -
          ∑ᶠ _ : (PEmpty ⊕ PEmpty) × Bool ⊕ Bool, (1 : ℤ)
    simp [finsum_eq_sum_of_fintype]
  · refine (fiberSum_of_forall_eq _ fun _ => hr _ _).trans
      (Eq.trans ?_ (fiberSum_of_forall_eq _ fun _ => hr _ _).symm)
    show (∑ᶠ a : Unit ⊕ Unit, Sum.elim (fun _ => 0) (fun _ => 0) a) =
      ∑ᶠ a : Bool ⊕ ((PEmpty ⊕ PEmpty × Bool ⊕ Bool) ⊕ Unit), Sum.elim (fun _ => 0)
        (Sum.elim (fun _ => 0) fun _ => 0) a
    simp [finsum_eq_sum_of_fintype]

/-- The strips over two arcs with a dot on one of them. -/
def dottedStrips (σ : Bool ≃ Bool) (b : Bool) : TangleSurface (arcs σ) (arcs σ) :=
  (TangleSurface.product (arcs σ)).withDots (stripDots σ fun i => if i = b then 1 else 0)

/-- **A saddle and its reverse** are the sum of the two ways of putting a dot on a strip. -/
theorem saddle_comp_saddle {R : Type} [CommRing R] {ω : Rˣ} {σ τ : Bool ≃ Bool} (h : σ ≠ τ) :
    (TangleCob.ofSurface (saddle h) : (TangleCob.of (arcs σ) : TangleCob Bool Bool ω) ⟶ _) ≫
        TangleCob.ofSurface (saddle h.symm) =
      TangleCob.ofSurface (dottedStrips σ true) + TangleCob.ofSurface (dottedStrips σ false) := by
  let F : DisorientedSurface (DisorientedSmoothing.ofCircles Bool) DisorientedSmoothing.empty →
    TangleSurface ((arcs σ).beside (DisorientedSmoothing.ofCircles Bool)) (arcs σ) :=
      (TangleSurface.product (arcs σ)).insert
  let d : Bool → DisorientedSurface (DisorientedSmoothing.ofCircles Bool)
    DisorientedSmoothing.empty := fun b =>
      LocalPicture.discPair.withDots fun r : Bool => if r = b then 1 else 0
  have hr : (⟨DisorientedSmoothing.ofCircles Bool, Finsupp.single LocalPicture.tube 1 -
      Finsupp.single (d true) 1 - Finsupp.single (d false) 1⟩ : LocalCombination R) ∈
        localRelations R ω := by
    have h : d false = LocalPicture.discPair.withDots fun r : Bool => if r then 0 else 1 :=
      congrArg LocalPicture.discPair.withDots (funext fun r : Bool => by cases r <;> rfl)
    rw [h]
    simp [localRelations, d]
  have key : (TangleCob.ofSurface (F LocalPicture.tube) :
      (TangleCob.of _ : TangleCob Bool Bool ω) ⟶ TangleCob.of (arcs σ)) =
        TangleCob.ofSurface (F (d true)) + TangleCob.ofSurface (F (d false)) := by
    let A : DisorientedSurface (DisorientedSmoothing.ofCircles Bool) DisorientedSmoothing.empty →
        (Free.of R ((arcs σ).beside (DisorientedSmoothing.ofCircles Bool)) ⟶ Free.of R (arcs σ)) :=
      fun P => Finsupp.single (TangleCobordism.mk (F P)) 1
    have e : insertRelation (arcs σ) (⟨DisorientedSmoothing.ofCircles Bool,
        Finsupp.single LocalPicture.tube 1 - Finsupp.single (d true) 1 -
          Finsupp.single (d false) 1⟩ : LocalCombination R) =
            A LocalPicture.tube - A (d true) - A (d false) :=
      Finsupp.mapDomain_sub.trans (congrArg₂ (· - ·) (Finsupp.mapDomain_sub.trans
        (congrArg₂ (· - ·) Finsupp.mapDomain_single Finsupp.mapDomain_single))
          Finsupp.mapDomain_single)
    have h := TangleCob.map_insertRelation hr (arcs σ)
    rw [e, Functor.map_sub, Functor.map_sub, sub_eq_zero] at h
    exact sub_eq_iff_eq_add'.1 h
  have hF : ∀ b, (TangleCob.ofSurface (holed σ) : (TangleCob.of _ : TangleCob Bool Bool ω) ⟶ _) ≫
      TangleCob.ofSurface (F (d b)) = TangleCob.ofSurface (dottedStrips σ b) := fun b =>
    (TangleCob.ofSurface_comp _ _).trans (TangleCob.ofSurface_congr (holed_comp_discs σ _))
  rw [TangleCob.ofSurface_comp, ← TangleCob.ofSurface_congr (holed_comp_tube h),
    ← TangleCob.ofSurface_comp]
  refine (congrArg (TangleCob.ofSurface (holed σ) ≫ ·) key).trans ?_
  exact (Preadditive.comp_add _ _ _ _ _ _).trans (congrArg₂ (· + ·) (hF true) (hF false))

end FurtherTheory

end
