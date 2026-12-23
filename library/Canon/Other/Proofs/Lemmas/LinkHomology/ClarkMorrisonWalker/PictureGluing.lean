import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Regluing
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.LinearCobordism

/-!
# A picture glued into a surface

A surface to a diagram beside the boundary of a picture, under the picture glued beside a product,
is known once the seams are joined at the marks of the picture and the regions glued along its
circles and seams: the product adds nothing.

## Main definitions

* `ClarkMorrisonWalker.DisorientedSurface.PictureJoined`,
  `ClarkMorrisonWalker.DisorientedSurface.lowerPiece`,
  `ClarkMorrisonWalker.DisorientedSurface.upperPiece`.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.exists_stack_insertPicture`,
  `ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_stack_insertPicture`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open BarNatan ComponentData Sum Relation

variable {S T M : DisorientedSmoothing}

namespace DisorientedSurface

variable (W : DisorientedSurface S (DisorientedSmoothing.disjointUnion T M))
  (P : DisorientedSurface M DisorientedSmoothing.empty)

/-- A seam below the picture and one of the picture end in one of its marks. -/
def PictureJoined (a b : W.Seam ⊕ P.Seam) : Prop :=
  ∃ m : M.Mark, a = inl (W.seamOf (inr (inr m))) ∧ b = inr (P.seamOf (inl m))

variable {W P} {Z : Type} (k : W.Seam ⊕ P.Seam → Z)

/-- The atoms below the picture, its seams renamed and its circles kept apart. -/
def lowerPiece : SurfaceAtom S (DisorientedSmoothing.disjointUnion T M) W.Seam →
    SurfaceAtom S T Z ⊕ M.Circle :=
  Sum.elim (inl ∘ inl) (Sum.elim (Sum.map (inr ∘ inl) id)
    fun x => inl (inr (inr (k (inl x.1), x.2))))

/-- The atoms of the picture, its seams renamed and its circles kept apart. -/
def upperPiece : SurfaceAtom M DisorientedSmoothing.empty P.Seam →
    SurfaceAtom S T Z ⊕ M.Circle :=
  Sum.elim inr (Sum.elim Fin.elim0 fun x => inl (inr (inr (k (inr x.1), x.2))))

/-- The seams and regions of a surface under a picture glued beside a product, once the seams
are named by the joined seams. -/
theorem exists_stack_insertPicture [Fintype Z] [DecidableEq Z] (o : S.Mark ⊕ T.Mark → Z)
    (k : W.Seam ⊕ P.Seam → Z) (hk : ∀ a b, PictureJoined W P a b → k a = k b)
    (hsurj : ∀ z, ∃ a, k a = z) (hconn : ∀ a b, k a = k b → EqvGen (PictureJoined W P) a b)
    (hs : ∀ m, k (inl (W.seamOf (inl m))) = o (inl m))
    (ht : ∀ m, k (inl (W.seamOf (inr (inl m)))) = o (inr m)) :
    ∃ e : (W.stack (insertPicture T P)).Seam ≃ Z,
      (∀ m, e ((W.stack (insertPicture T P)).seamOf m) = o m) ∧
      (W.stack (insertPicture T P)).regions.map (ComponentData.map (renameSeams e)) =
        (amalgamate (W.regions.map (ComponentData.map (lowerPiece k)) +
          P.regions.map (ComponentData.map (upperPiece k)))).map
            (comap (inl : SurfaceAtom S T Z → SurfaceAtom S T Z ⊕ M.Circle)) := by
  classical
  set G := insertPicture T P with hG
  let k' : W.Seam ⊕ (T.Mark ⊕ P.Seam) → Z :=
    Sum.elim (k ∘ inl) (Sum.elim (fun t => k (inl (W.seamOf (inr (inl t))))) (k ∘ inr))
  have hk' : ∀ m, k' (inl (W.seamOf (inr m))) = k' (inr (G.seamOf (inl m))) := by
    rintro (t | m)
    · rfl
    · exact hk _ _ ⟨m, rfl, rfl⟩
  let q : W.StackedSeam G → Z :=
    Quot.lift k' fun a b ⟨m, ha, hb⟩ => by subst ha hb; exact hk' m
  have hred : ∀ a : W.Seam ⊕ (T.Mark ⊕ P.Seam), ∃ c : W.Seam ⊕ P.Seam, k c = k' a ∧
      (Quot.mk _ a : W.StackedSeam G) = Quot.mk _ (c.map id inr) := by
    rintro (z | t | z)
    · exact ⟨inl z, rfl, rfl⟩
    · refine ⟨inl (W.seamOf (inr (inl t))), rfl, (Quot.sound ?_).symm⟩
      exact ⟨inl t, rfl, rfl⟩
    · exact ⟨inr z, rfl, rfl⟩
  have hglue : ∀ c d, EqvGen (PictureJoined W P) c d →
      (Quot.mk _ (c.map id inr) : W.StackedSeam G) = Quot.mk _ (d.map id inr) := by
    intro c d h
    induction h with
    | rel u v h =>
      obtain ⟨m, rfl, rfl⟩ := h
      exact Quot.sound ⟨inr m, rfl, rfl⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hq : Function.Bijective q := by
    refine ⟨?_, fun z => ?_⟩
    · intro a b
      induction a using Quot.ind with | mk a => ?_
      induction b using Quot.ind with | mk b => ?_
      intro hab
      obtain ⟨c, hc, hac⟩ := hred a
      obtain ⟨d, hd, hbd⟩ := hred b
      rw [hac, hbd]
      exact hglue c d (hconn c d (hc.trans (hab.trans hd.symm)))
    · obtain ⟨z | z, rfl⟩ := hsurj z
      exacts [⟨Quot.mk _ (inl z), rfl⟩, ⟨Quot.mk _ (inr (inr z)), rfl⟩]
  let e : W.StackedSeam G ≃ Z := Equiv.ofBijective q hq
  refine ⟨e, ?_, ?_⟩
  · rintro (m | m)
    exacts [hs m, ht m]
  let ν : W.StackAtom G → SurfaceAtom S T Z ⊕ M.Circle :=
    Sum.elim (inl ∘ inl) (Sum.elim (Sum.map (inr ∘ inl) id)
      (inl ∘ inr ∘ Sum.map id (Prod.map e id)))
  set X := stackPieces W G with hX
  have hlow : ν ∘ lowerAtom W G = lowerPiece k := by
    funext a; rcases a with a | (a | a) | ⟨z, b⟩ <;> rfl
  have hup : ∀ a, ν (upperAtom W G (Sum.map (Relabelling.refl _).circle
      (Sum.map (Relabelling.sumEmpty T).circle id) (rightAtom a))) = upperPiece k a := by
    rintro (a | a | ⟨z, b⟩)
    exacts [rfl, a.elim0, rfl]
  -- the product adds nothing
  have hW : ∀ a : SurfaceAtom S (DisorientedSmoothing.disjointUnion T M) W.Seam,
      ∃ r ∈ W.regions, a ∈ r.boundary := fun a => by
    obtain ⟨r, hr, hc⟩ := Multiset.countP_pos.1 (Nat.one_pos.trans_eq (W.countP_eq_one a).symm)
    exact ⟨r, hr, hc⟩
  have hmap : amalgamate (X.map (ComponentData.map ν)) =
      amalgamate (W.regions.map (ComponentData.map (lowerPiece k)) +
        P.regions.map (ComponentData.map (upperPiece k))) := by
    set Y := W.regions.map (ComponentData.map (lowerPiece k)) +
        P.regions.map (ComponentData.map (upperPiece k))
    let Z₀ := ((((DisorientedSurface.refl T).regions.map (ComponentData.map leftAtom)).map
      (ComponentData.map (Sum.map (Relabelling.refl _).circle
        (Sum.map (Relabelling.sumEmpty T).circle id)))).map
      (ComponentData.map (upperAtom W G))).map (ComponentData.map ν)
    have hsplit : X.map (ComponentData.map ν) = Z₀ + Y := by
      show (W.regions.map _ + ((_ + _ : Multiset (ComponentData _)).map _).map _).map _ = _
      refine (Multiset.map_add _ _ _).trans (Eq.trans ?_ (add_left_comm _ _ _))
      refine congrArg₂ (· + ·) ?_ (((congrArg _ ((congrArg _ (Multiset.map_add _ _ _)).trans
        (Multiset.map_add _ _ _))).trans (Multiset.map_add _ _ _)).trans
          (congrArg₂ (· + ·) rfl ?_))
      · refine (Multiset.map_map _ _ _).trans (Multiset.map_congr rfl fun r _ => ?_)
        exact (ComponentData.map_map _ _ r).trans (congrArg (fun f => ComponentData.map f r) hlow)
      · refine (Multiset.map_map _ _ _).trans ((Multiset.map_map _ _ _).trans
          ((Multiset.map_map _ _ _).trans (Multiset.map_congr rfl fun r _ => ?_)))
        exact ((congrArg (ComponentData.map ν) ((congrArg (ComponentData.map (upperAtom W G))
          (ComponentData.map_map _ _ r)).trans (ComponentData.map_map _ _ r))).trans
            (ComponentData.map_map _ _ r)).trans
              (congrArg (fun f => ComponentData.map f r) (funext hup))
    rw [hsplit]
    refine amalgamate_add_of_forall_subset fun p hp => ?_
    obtain ⟨r₃, h₃, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨r₂, h₂, rfl⟩ := Multiset.mem_map.1 h₃
    obtain ⟨r₁, h₁, rfl⟩ := Multiset.mem_map.1 h₂
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 h₁
    obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.1 hr
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hB
    refine ⟨rfl, rfl, ?_, ?_⟩
    · refine ((((Finset.Nonempty.image ?_ _).image _).image _).image _)
      rcases x with c | y <;> exact Finset.insert_nonempty _ _
    -- the two atoms of a product piece lie on one region below
    have key :
        ∀ u v : SurfaceAtom S (DisorientedSmoothing.disjointUnion T M) W.Seam,
        (∀ r ∈ W.regions, u ∈ r.boundary → v ∈ r.boundary) →
        ∃ Q ∈ amalgamate Y, lowerPiece k u ∈ Q.boundary ∧ lowerPiece k v ∈ Q.boundary := by
      intro u v huv
      obtain ⟨r, hr, hu⟩ := hW u
      have hmem : r.map (lowerPiece k) ∈ Y :=
        Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hr))
      obtain ⟨Q, hQ, huQ⟩ := exists_mem_amalgamate_iff.2
        ⟨_, hmem, Finset.mem_image_of_mem _ hu⟩
      exact ⟨Q, hQ, huQ, mem_boundary_of_share hQ hmem (Finset.mem_image_of_mem _ hu)
        (Finset.mem_image_of_mem _ (huv r hr hu)) huQ⟩
    rcases x with c | ⟨t, b⟩
    · obtain ⟨Q, hQ, h₁, -⟩ := key (inr (inl (inl c))) (inr (inl (inl c))) fun _ _ h => h
      refine ⟨Q, hQ, fun a ha => ?_⟩
      obtain ⟨a₃, ha₃, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.1 ha₃
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.1 ha₂
      obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.1 ha₁
      rcases Finset.mem_insert.1 ha₀ with rfl | ha₀
      · exact h₁
      · obtain rfl := Finset.mem_singleton.1 ha₀
        exact h₁
    · obtain ⟨Q, hQ, h₁, h₂⟩ := key (sideAtom W.seamOf (inr (inl t), b))
        (sideAtom W.seamOf (inr (inl (T.interval (t, b)).1), (T.interval (t, b)).2))
        fun r hr hu => by
          have := (W.isRegion r hr).1 (inr (inl t), b)
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩)
          exact (Finset.mem_filter.1 this).2
      refine ⟨Q, hQ, fun a ha => ?_⟩
      obtain ⟨a₃, ha₃, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.1 ha₃
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.1 ha₂
      obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.1 ha₁
      rcases Finset.mem_insert.1 ha₀ with rfl | ha₀
      · exact h₁
      · obtain rfl := Finset.mem_singleton.1 ha₀
        exact h₂
  -- each middle circle shares its component with the circle above it
  have pair : ∀ Q ∈ amalgamate X, ∀ c : T.Circle,
      inr (inl (inl c)) ∈ Q.boundary ↔ inr (inr (inl c)) ∈ Q.boundary := fun Q hQ c => by
    have hp : (⟨{inr (inl (inl c)), inr (inr (inl c))}, 0, 0⟩ :
        ComponentData (W.StackAtom G)) ∈ X := by
      refine Multiset.mem_add.2 (.inr (Multiset.mem_map.2
        ⟨⟨{inl (inl c), inr (inl c)}, 0, 0⟩, ?_, ?_⟩))
      · refine Multiset.mem_map.2 ⟨⟨{inl (inl c), inr (inl (inl c))}, 0, 0⟩,
          Multiset.mem_add.2 (.inl (Multiset.mem_map.2 ⟨⟨{inl c, inr (inl c)}, 0, 0⟩,
            Multiset.mem_map.2 ⟨_, Finset.mem_image.2 ⟨inl c, Finset.mem_univ _, rfl⟩, rfl⟩,
            ?_⟩)), ?_⟩ <;>
          ext1 <;> simp [leftAtom] <;> rfl
      · ext1 <;> simp [upperAtom]
    exact GluedTogether.of_mem hp (by simp) (by simp) Q hQ
  show (stackedRegions W G).map (ComponentData.map (renameSeams e)) = _
  rw [← hmap, stackedRegions, Multiset.map_map]
  refine (Multiset.map_congr rfl fun Q hQ => ?_).trans ((Multiset.map_map _ _ _).symm.trans
    (congrArg (Multiset.map (comap inl)) (amalgamate_map_of_forall ν ?_).symm))
  · ext1
    · ext a
      simp only [Function.comp_apply, map_boundary, Finset.mem_image, mem_comap_boundary]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, hx, by rcases x with x | x | x <;> rfl⟩
      · rintro ⟨x, hx, hxa⟩
        rcases x with c | (c | c) | y
        · exact ⟨inl c, hx, by simp [ν] at hxa; simpa [renameSeams] using hxa⟩
        · exact ⟨inr (inl c), (pair Q hQ c).1 hx, by
            simp [ν] at hxa; simpa [renameSeams] using hxa⟩
        · simp [ν] at hxa
        · exact ⟨inr y, hx, by
            simp [ν] at hxa
            rcases y with y | y <;> simpa [renameSeams] using hxa⟩
    all_goals rfl
  · intro Q hQ Q' _ a ha b _ hab
    rcases a with a | (a | a) | a | ⟨a, i⟩ <;> rcases b with b | (b | b) | b | ⟨b, j⟩ <;>
      simp [ν, e.injective.eq_iff] at hab
    · exact hab ▸ ha
    · exact hab ▸ ha
    · exact hab ▸ (pair Q hQ a).1 ha
    · exact hab ▸ ha
    · exact hab ▸ (pair Q hQ a).2 ha
    · exact hab ▸ ha
    · obtain ⟨rfl, rfl⟩ := hab
      exact ha

/-- A surface under a picture glued beside a product is any surface with the joined seams and the
glued regions. -/
theorem isHomeomorphic_stack_insertPicture (H : DisorientedSurface S T)
    (k : W.Seam ⊕ P.Seam → H.Seam) (hk : ∀ a b, PictureJoined W P a b → k a = k b)
    (hsurj : ∀ z, ∃ a, k a = z) (hconn : ∀ a b, k a = k b → EqvGen (PictureJoined W P) a b)
    (hs : ∀ m, k (inl (W.seamOf (inl m))) = H.seamOf (inl m))
    (ht : ∀ m, k (inl (W.seamOf (inr (inl m)))) = H.seamOf (inr m))
    (hreg : (amalgamate (W.regions.map (ComponentData.map (lowerPiece k)) +
        P.regions.map (ComponentData.map (upperPiece k)))).map
      (comap (inl : SurfaceAtom S T H.Seam → SurfaceAtom S T H.Seam ⊕ M.Circle)) = H.regions) :
    (W.stack (insertPicture T P)).IsHomeomorphic H :=
  let ⟨e, he, hr⟩ := exists_stack_insertPicture H.seamOf k hk hsurj hconn hs ht
  ⟨e, he, hr.trans hreg⟩

end DisorientedSurface

end Canon.ClarkMorrisonWalker

end
