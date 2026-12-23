import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Amalgamation
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Regluing
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.PictureGluing
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StackLaws
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Operations

/-!
# Euler characteristic decides glued surfaces

Among the surfaces without dots and closed regions in which given parts of the boundary lie on
common regions, the one with a region of genus zero for each part has the greatest Euler
characteristic, and is the only one with that value. So a stack is known from its seams, from what
is glued in it, and from the sum of the Euler characteristics of its layers.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.four_mul_eulerChar_ofPieces`;
* `ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_ofPieces`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open BarNatan ComponentData Sum Relation

variable {S T : DisorientedSmoothing}

namespace DisorientedSurface

variable {Z Q : Type} [Fintype Z] [DecidableEq Z] [DecidableEq Q] {o : S.Mark ⊕ T.Mark → Z}
  {piece : SurfaceAtom S T Z → Q}

variable (o piece) in
/-- The degree of a piece that is a region of genus zero. -/
def pieceDegree (q : Q) : ℤ :=
  4 * (2 - (((Finset.univ.filter fun a => piece a = q).image (boundaryCurve o)).card : ℤ)) -
    (Finset.univ.filter fun x => piece (sideAtom o x) = q).card

/-- The degrees of the pieces add up to four times the Euler characteristic. -/
theorem four_mul_eulerChar_ofPieces (h₁ h₂ h₃) :
    4 * (ofPieces o h₁ h₂ piece h₃).eulerChar =
      ∑ q ∈ Finset.univ.image piece, pieceDegree o piece q := by
  rw [DisorientedSurface.four_mul_eulerChar]
  exact congrArg Multiset.sum (Multiset.map_map _ _ _)

omit [Fintype Z] [DecidableEq Z] [DecidableEq Q] in
/-- Pieces are unions of boundary curves. -/
theorem piece_eq_of_eqvGen
    (h₃ : ∀ x, piece (sideAtom o (boundaryInterval S T x)) = piece (sideAtom o x))
    {a b : SurfaceAtom S T Z} (h : EqvGen (IntervalStep o) a b) : piece a = piece b := by
  induction h with
  | rel a b h => obtain ⟨x, rfl, rfl⟩ := h; exact (h₃ x).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A region that is a union of pieces has at most their degrees together, less eight for each
piece after the first, and this only at genus zero. -/
theorem degree_le_of_pieces
    (h₃ : ∀ x, piece (sideAtom o (boundaryInterval S T x)) = piece (sideAtom o x))
    {p : ComponentData (SurfaceAtom S T Z)} (hp : IsRegion o p)
    (hsat : ∀ a b, piece a = piece b → a ∈ p.boundary → b ∈ p.boundary) :
    p.degree + 8 * (p.boundary.image piece).card ≤
      ∑ q ∈ p.boundary.image piece, pieceDegree o piece q + 8 := by
  classical
  set J := p.boundary.image piece
  have hfib : ∀ q ∈ J, Finset.univ.filter (fun a => piece a = q) =
      p.boundary.filter fun a => piece a = q := fun q hq => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hq
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨hsat b a h.symm hb, h⟩, And.right⟩
  have hcurves : (p.boundary.image (boundaryCurve o)).card =
      ∑ q ∈ J, ((Finset.univ.filter fun a => piece a = q).image (boundaryCurve o)).card := by
    rw [← Finset.card_biUnion]
    · refine congrArg Finset.card ?_
      ext C
      simp only [Finset.mem_image, Finset.mem_biUnion]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨piece a, Finset.mem_image_of_mem _ ha, a, by simp, rfl⟩
      · rintro ⟨q, hq, a, ha, rfl⟩
        rw [hfib q hq] at ha
        exact ⟨a, (Finset.mem_filter.1 ha).1, rfl⟩
    · intro q _ q' _ hne
      refine Finset.disjoint_left.2 fun C hC hC' => hne ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hC
      obtain ⟨b, hb, e⟩ := Finset.mem_image.1 hC'
      exact (Finset.mem_filter.1 ha).2.symm.trans
        ((piece_eq_of_eqvGen h₃ (boundaryCurve_eq_iff.1 e.symm)).trans (Finset.mem_filter.1 hb).2)
  have hsides : (regionSides o p).card =
      ∑ q ∈ J, (Finset.univ.filter fun x => piece (sideAtom o x) = q).card := by
    rw [← Finset.card_biUnion]
    · refine congrArg Finset.card ?_
      ext x
      simp only [regionSides, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      refine ⟨fun hx => ⟨_, Finset.mem_image_of_mem _ hx, rfl⟩, ?_⟩
      rintro ⟨q, hq, rfl⟩
      exact (Finset.mem_filter.1 ((Finset.ext_iff.1 (hfib _ hq) (sideAtom o x)).1
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩))).1
    · intro q _ q' _ hne
      exact Finset.disjoint_left.2 fun x hx hx' =>
        hne ((Finset.mem_filter.1 hx).2.symm.trans (Finset.mem_filter.1 hx').2)
  obtain ⟨-, g, hg⟩ := hp
  rw [hsides, hcurves] at hg
  simp only [pieceDegree, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, Nat.cast_sum] at hg ⊢
  omega

/-- A surface without dots and closed regions in which each piece lies on one region, of Euler
characteristic at least that of the surface made of these pieces, is homeomorphic to it. -/
theorem isHomeomorphic_ofPieces (h₁ h₂ h₃) (H : DisorientedSurface S T) (hu : H.IsUndotted)
    (hne : ∀ p ∈ H.regions, p.boundary.Nonempty) (e : H.Seam ≃ Z)
    (he : ∀ m, e (H.seamOf m) = o m)
    (hglue : ∀ a b, piece (renameSeams e a) = piece (renameSeams e b) →
      ∀ p ∈ H.regions, a ∈ p.boundary → b ∈ p.boundary)
    (hχ : (ofPieces o h₁ h₂ piece h₃).eulerChar ≤ H.eulerChar) :
    H.IsHomeomorphic (ofPieces o h₁ h₂ piece h₃) := by
  classical
  refine ⟨e, he, ?_⟩
  set R := H.regions.map (ComponentData.map (renameSeams (S := S) (T := T) e)) with hR
  have hρ : Function.Bijective (renameSeams (S := S) (T := T) e) :=
    Function.bijective_id.sumMap (Function.bijective_id.sumMap
      (e.bijective.prodMap Function.bijective_id))
  have hcount : ∀ a, R.countP (fun p => a ∈ p.boundary) = 1 := fun a => by
    obtain ⟨a, rfl⟩ := hρ.2 a
    rw [hR, Multiset.countP_map, ← Multiset.countP_eq_card_filter, ← H.countP_eq_one a]
    exact Multiset.countP_congr rfl fun p _ => propext (Finset.mem_image.trans
      ⟨fun ⟨b, hb, h⟩ => hρ.1 h ▸ hb, fun h => ⟨a, h, rfl⟩⟩)
  have hne' : ∀ p ∈ R, p.boundary.Nonempty := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    exact (hne q hq).image _
  have hsat : ∀ p ∈ R, ∀ a b, piece a = piece b → a ∈ p.boundary → b ∈ p.boundary := by
    intro p hp a b hab ha
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b, rfl⟩ := hρ.2 b
    exact Finset.mem_image_of_mem _ (hglue a b hab q hq ha')
  have hreg : ∀ p ∈ R, IsRegion o p := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    exact (H.isRegion q hq).map (k := id) hρ.1 Function.injective_id
      (fun x => congrArg (fun z => inr (inr (z, x.2))) (he x.1)) (fun _ => rfl)
      fun y _ _ => ⟨y, rfl⟩
  -- every piece is inside one region
  have honce : ∀ q ∈ Finset.univ.image piece,
      R.countP (fun p => q ∈ p.boundary.image piece) = 1 := fun q hq => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hq
    rw [← hcount a]
    refine Multiset.countP_congr rfl fun p hp => propext ⟨fun h => ?_, fun h =>
      Finset.mem_image_of_mem _ h⟩
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 h
    exact hsat p hp b a hba hb
  have hswap : ∀ (w : Q → ℤ), (R.map fun p => ∑ q ∈ p.boundary.image piece, w q).sum =
      ∑ q ∈ Finset.univ.image piece, w q := by
    intro w
    have hF : ∀ F : Multiset (ComponentData (SurfaceAtom S T Z)),
        (F.map fun p => ∑ q ∈ p.boundary.image piece, w q).sum =
          ∑ q ∈ Finset.univ.image piece,
            (F.countP fun p => q ∈ p.boundary.image piece) * w q := by
      intro F
      induction F using Multiset.induction with
      | empty => simp
      | cons p F ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.countP_cons, Nat.cast_add,
          add_mul, Finset.sum_add_distrib]
        rw [add_comm]
        refine congrArg _ ?_
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.2
          (Finset.image_subset_image (Finset.subset_univ _))]
    rw [hF R]
    exact Finset.sum_congr rfl fun q hq => by rw [honce q hq, Nat.cast_one, one_mul]
  have hone : ∀ p ∈ R, 1 ≤ (p.boundary.image piece).card := fun p hp =>
    Finset.card_pos.2 ((hne' p hp).image _)
  have hsum : (R.map fun p => ∑ q ∈ p.boundary.image piece, pieceDegree o piece q).sum ≤
      (R.map ComponentData.degree).sum := by
    rw [hswap, ← four_mul_eulerChar_ofPieces h₁ h₂ h₃, hR, Multiset.map_map]
    show _ ≤ (H.regions.map ComponentData.degree).sum
    rw [← DisorientedSurface.four_mul_eulerChar]
    omega
  -- so all bounds are sharp
  have hle : ∀ p ∈ R, p.degree ≤ ∑ q ∈ p.boundary.image piece, pieceDegree o piece q := by
    intro p hp
    have := degree_le_of_pieces h₃ (hreg p hp) (hsat p hp)
    have := hone p hp
    omega
  have heq : ∀ p ∈ R, p.degree = ∑ q ∈ p.boundary.image piece, pieceDegree o piece q := by
    intro p hp
    by_contra hne
    exact absurd hsum (not_le.2 (Multiset.sum_lt_sum hle ⟨p, hp, lt_of_le_of_ne (hle p hp) hne⟩))
  refine eq_of_forall_mem hcount (fun a => ?_) (fun p hp => hne' p hp) ?_ fun p hp => ?_
  · exact (ofPieces o h₁ h₂ piece h₃).countP_eq_one a
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨a, (@Finset.mem_filter _ _ (_) _ _).2 ⟨Finset.mem_univ a, rfl⟩⟩
  · have hk : (p.boundary.image piece).card = 1 := by
      have := degree_le_of_pieces h₃ (hreg p hp) (hsat p hp)
      have := hone p hp
      have := heq p hp
      omega
    obtain ⟨q, hq⟩ := Finset.card_eq_one.1 hk
    obtain ⟨a, ha, haq⟩ := Finset.mem_image.1 (hq ▸ Finset.mem_singleton_self q :
      q ∈ p.boundary.image piece)
    refine Multiset.mem_map.2 ⟨q, Finset.mem_image.2 ⟨a, Finset.mem_univ a, haq⟩, ?_⟩
    refine ComponentData.ext ?_ ?_ ?_
    · ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hb => hsat p hp a b (haq.trans hb.symm) ha, fun hb => ?_⟩
      exact Finset.mem_singleton.1 (hq ▸ Finset.mem_image_of_mem piece hb)
    · show pieceDegree o piece q = p.degree
      rw [heq p hp, hq, Finset.sum_singleton]
    · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hp
      exact (hu r hr).symm

variable {U M : DisorientedSmoothing}

/-- A picture glued beside a product has the Euler characteristic of the picture. -/
theorem eulerChar_insertPicture (P : DisorientedSurface M DisorientedSmoothing.empty) :
    (insertPicture T P).eulerChar = P.eulerChar := by
  have h : 4 * (insertPicture T P).eulerChar =
      4 * (DisorientedSurface.refl T).eulerChar + 4 * P.eulerChar := by
    rw [DisorientedSurface.four_mul_eulerChar, DisorientedSurface.four_mul_eulerChar,
      DisorientedSurface.four_mul_eulerChar]
    simp [insertPicture, sideBySide]
    exact congrArg₂ (· + ·) rfl rfl
  rw [eulerChar_refl, mul_zero, zero_add] at h
  omega

/-- A picture glued beside a product has no dots if the picture has none. -/
theorem IsUndotted.insertPicture {P : DisorientedSurface M DisorientedSmoothing.empty}
    (hP : P.IsUndotted) : (insertPicture T P).IsUndotted := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
  rcases Multiset.mem_add.1 hq with hq | hq <;> obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
  exacts [isUndotted_refl T r hr, hP r hr]

/-- Gluing leaves pieces with atoms only components with atoms. -/
theorem comap_nonempty_of_mem_amalgamate {A A' : Type*} [DecidableEq A]
    [Fintype A'] {f : A' → A} {X : Multiset (ComponentData A)}
    (hX : ∀ p ∈ X, p.boundary.Nonempty) (hout : ∀ a, ∃ b, GluedTogether X a (f b))
    {Q : ComponentData A} (hQ : Q ∈ amalgamate X) : (Q.comap f).boundary.Nonempty := by
  obtain ⟨a, ha⟩ := nonempty_of_mem_amalgamate hX hQ
  obtain ⟨b, hb⟩ := hout a
  exact ⟨b, (mem_comap_boundary f).2 ((hb Q hQ).1 ha)⟩

/-- A surface under a picture without circles glued beside a product, both without dots, is the
surface made of the pieces that it glues, if its Euler characteristic is not less. -/
theorem isHomeomorphic_stack_insertPicture_ofPieces [IsEmpty M.Circle] (h₁ h₂ h₃)
    {W : DisorientedSurface S (DisorientedSmoothing.disjointUnion T M)}
    {P : DisorientedSurface M DisorientedSmoothing.empty} (hW : W.IsUndotted) (hP : P.IsUndotted)
    (hWne : ∀ p ∈ W.regions, p.boundary.Nonempty) (hPne : ∀ p ∈ P.regions, p.boundary.Nonempty)
    (k : W.Seam ⊕ P.Seam → Z) (hk : ∀ a b, PictureJoined W P a b → k a = k b)
    (hsurj : ∀ z, ∃ a, k a = z) (hconn : ∀ a b, k a = k b → EqvGen (PictureJoined W P) a b)
    (hs : ∀ m, k (inl (W.seamOf (inl m))) = o (inl m))
    (ht : ∀ m, k (inl (W.seamOf (inr (inl m)))) = o (inr m))
    (hglue : ∀ a b, piece a = piece b → GluedTogether
      (W.regions.map (ComponentData.map (lowerPiece k)) +
        P.regions.map (ComponentData.map (upperPiece k))) (inl a) (inl b))
    (hχ : (ofPieces o h₁ h₂ piece h₃).eulerChar ≤ W.eulerChar + P.eulerChar) :
    (W.stack (insertPicture T P)).IsHomeomorphic (ofPieces o h₁ h₂ piece h₃) := by
  classical
  obtain ⟨e, he, hr⟩ := exists_stack_insertPicture o k hk hsurj hconn hs ht
  set X := W.regions.map (ComponentData.map (lowerPiece k)) +
    P.regions.map (ComponentData.map (upperPiece k))
  have hX : ∀ p ∈ X, p.boundary.Nonempty := fun p hp => by
    rcases Multiset.mem_add.1 hp with hp | hp <;> obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    exacts [(hWne q hq).image _, (hPne q hq).image _]
  have hout : ∀ a : SurfaceAtom S T Z ⊕ M.Circle, ∃ b, GluedTogether X a (inl b) := by
    rintro (a | c)
    exacts [⟨a, fun _ _ => Iff.rfl⟩, isEmptyElim c]
  refine isHomeomorphic_ofPieces h₁ h₂ h₃ _ (hW.stack hP.insertPicture) (fun p hp => ?_) e he
    (fun a b hab p hp ha => ?_) (by rwa [eulerChar_stack, eulerChar_insertPicture])
  · have := Multiset.mem_map_of_mem (ComponentData.map (renameSeams e)) hp
    rw [hr] at this
    obtain ⟨Q, hQ, hQp⟩ := Multiset.mem_map.1 this
    exact Finset.image_nonempty.1
      (congrArg ComponentData.boundary hQp ▸ comap_nonempty_of_mem_amalgamate hX hout hQ)
  · have := Multiset.mem_map_of_mem (ComponentData.map (renameSeams e)) hp
    rw [hr] at this
    obtain ⟨Q, hQ, hQp⟩ := Multiset.mem_map.1 this
    have hmem := congrArg ComponentData.boundary hQp
    have hρ : Function.Injective (renameSeams (S := S) (T := T) e) := Function.injective_id.sumMap
      (Function.injective_id.sumMap (e.injective.prodMap Function.injective_id))
    have ha' : renameSeams e a ∈ (Q.comap inl).boundary :=
      hmem ▸ Finset.mem_image_of_mem _ ha
    have hb' : renameSeams e b ∈ (Q.comap inl).boundary :=
      (mem_comap_boundary _).2 ((hglue _ _ hab Q hQ).1 ((mem_comap_boundary _).1 ha'))
    obtain ⟨c, hc, hcb⟩ := Finset.mem_image.1 (hmem ▸ hb' :
      renameSeams e b ∈ (p.map (renameSeams e)).boundary)
    exact hρ hcb ▸ hc

/-- A stack of surfaces without dots is the surface made of the pieces that it glues, if its
Euler characteristic is not less. -/
theorem isHomeomorphic_stack_ofPieces {o : S.Mark ⊕ U.Mark → Z} {piece : SurfaceAtom S U Z → Q}
    (h₁ h₂ h₃) {f : DisorientedSurface S T} {g : DisorientedSurface T U} (hf : f.IsUndotted)
    (hg : g.IsUndotted) (hfne : ∀ p ∈ f.regions, p.boundary.Nonempty)
    (hgne : ∀ p ∈ g.regions, p.boundary.Nonempty) (e : f.StackedSeam g ≃ Z)
    (he : ∀ m, e (stackedSeamOf f g m) = o m)
    (hmid : ∀ c : T.Circle, ∃ b, GluedTogether (stackPieces f g) (inr (inl c)) (outerAtom f g b))
    (hglue : ∀ a b, piece (renameSeams e a) = piece (renameSeams e b) →
      GluedTogether (stackPieces f g) (outerAtom f g a) (outerAtom f g b))
    (hχ : (ofPieces o h₁ h₂ piece h₃).eulerChar ≤ f.eulerChar + g.eulerChar) :
    (f.stack g).IsHomeomorphic (ofPieces o h₁ h₂ piece h₃) := by
  classical
  have hX : ∀ p ∈ stackPieces f g, p.boundary.Nonempty := fun p hp => by
    rcases Multiset.mem_add.1 hp with hp | hp <;> obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    exacts [(hfne q hq).image _, (hgne q hq).image _]
  have hout : ∀ a, ∃ b, GluedTogether (stackPieces f g) a (outerAtom f g b) := by
    rintro (c | c | a)
    exacts [⟨inl c, fun _ _ => Iff.rfl⟩, hmid c, ⟨inr a, fun _ _ => Iff.rfl⟩]
  refine isHomeomorphic_ofPieces h₁ h₂ h₃ _ (hf.stack hg) (fun p hp => ?_) e he
    (fun a b hab p hp ha => ?_) (by rwa [eulerChar_stack])
  · obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hp
    exact comap_nonempty_of_mem_amalgamate hX hout hQ
  · obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hp
    exact (mem_comap_boundary _).2 ((hglue a b hab Q hQ).1 ((mem_comap_boundary _).1 ha))

end DisorientedSurface

end Canon.ClarkMorrisonWalker

end
