import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.RegionTransfer
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Bracket

/-!
# Surfaces between states upside down

A surface given by seams and links is, upside down, given by the same seams and links with the
ends exchanged.

## Main results

* `Canon.ClarkMorrisonWalker.ofSurface_reverse_stateSurface`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan LinkHomology Sum Relation DisorientedSurface CategoryTheory

section links

variable {S T : DisorientedSmoothing} {mate : S.Mark ⊕ T.Mark → S.Mark ⊕ T.Mark}
  {mate' : T.Mark ⊕ S.Mark → T.Mark ⊕ S.Mark}

theorem isEntry_swap (m : S.Mark ⊕ T.Mark) : isEntry T S m.swap = !isEntry S T m := by
  cases m <;> simp [isEntry]

/-- A pairing, with the ends exchanged. -/
theorem IsSeamPairing.swap (h : IsSeamPairing mate) :
    IsSeamPairing (S := T) (T := S) fun m => (mate m.swap).swap :=
  ⟨fun m => by simp [h.1 m.swap], fun m => by
    rw [isEntry_swap, h.2, ← Sum.swap_swap m, isEntry_swap (m := m.swap), Sum.swap_swap]⟩

theorem seamOf_val_of_exit (h : IsSeamPairing mate) {m : S.Mark ⊕ T.Mark}
    (hm : isEntry S T m = false) : (h.seamOf m).1 = mate m :=
  congrArg Subtype.val (dif_neg (by simp [hm]))

/-- The seams of a pairing, named at the other end. -/
def reverseSeam (h : IsSeamPairing mate) (h' : IsSeamPairing mate')
    (hm : ∀ m, mate' m.swap = (mate m).swap) : PairingSeam S T ≃ PairingSeam T S where
  toFun z := h'.seamOf z.1.swap
  invFun z := h.seamOf z.1.swap
  left_inv z := (h.seamOf_eq_iff _ _).2 (.inr (by
    rw [seamOf_val_of_exit h' (by simp [isEntry_swap, z.2]), hm, swap_swap]))
  right_inv z := (h'.seamOf_eq_iff _ _).2 (.inr (by
    rw [seamOf_val_of_exit h (by simp [isEntry_swap, z.2]), ← hm, swap_swap]))

variable {link : SurfaceAtom S T (PairingSeam S T) → SurfaceAtom S T (PairingSeam S T) → Prop}
  {link' : SurfaceAtom T S (PairingSeam T S) → SurfaceAtom T S (PairingSeam T S) → Prop}
  (h : IsSeamPairing mate) (h' : IsSeamPairing mate') (hm : ∀ m, mate' m.swap = (mate m).swap)

theorem reverseSeam_seamOf (m : S.Mark ⊕ T.Mark) :
    reverseSeam h h' hm (h.seamOf m) = h'.seamOf m.swap := by
  rcases (h.seamOf_eq_iff m _).1 rfl with e | e
  · exact congrArg (fun x => h'.seamOf x) (congrArg Sum.swap e).symm
  · refine ((h'.seamOf_eq_iff _ _).2 ?_).symm
    have he : m.swap = mate' (h.seamOf m).1.swap := (congrArg Sum.swap e).trans (hm _).symm
    show m.swap = (h'.seamOf _).1 ∨ m.swap = mate' (h'.seamOf _).1
    rcases (h'.seamOf_eq_iff (h.seamOf m).1.swap _).1 rfl with e' | e'
    · exact .inr (he.trans (congrArg mate' e'))
    · exact .inl (he.trans ((congrArg mate' e').trans (h'.1 _)))

/-- An upside-down surface of seams and links is that of the exchanged seams and links. -/
theorem isHomeomorphic_reverse_ofLinks
    (hlink : ∀ u v, link' (renameSeams (reverseSeam h h' hm) (swapAtom u))
      (renameSeams (reverseSeam h h' hm) (swapAtom v)) ↔ link v u) :
    (ofLinks h link).reverse.IsHomeomorphic (ofLinks h' link') := by
  set F := reverseSeam h h' hm
  refine ⟨F, fun m => (reverseSeam_seamOf h h' hm m.swap).trans (by rw [swap_swap]; rfl), ?_⟩
  let φ : SurfaceAtom S T (PairingSeam S T) → SurfaceAtom T S (PairingSeam T S) :=
    fun u => renameSeams F (swapAtom u)
  let k : BoundarySide S T → BoundarySide T S := fun x => (x.1.swap, x.2)
  have hφ : Function.Bijective φ := by
    refine Function.bijective_iff_has_inverse.2
      ⟨fun u => swapAtom (renameSeams F.symm u), ?_, ?_⟩ <;> rintro (a | a | ⟨z, b⟩) <;>
      simp [φ, renameSeams, swapAtom]
  have hk : Function.Bijective k :=
    Function.bijective_iff_has_inverse.2 ⟨fun x => (x.1.swap, x.2), fun x => by simp [k],
      fun x => by simp [k]⟩
  have hside : ∀ x, φ (sideAtom h.seamOf x) = sideAtom h'.seamOf (k x) := fun x =>
    congrArg (fun z => inr (inr (z, x.2))) (reverseSeam_seamOf h h' hm x.1)
  have hint : ∀ x, boundaryInterval T S (k x) = k (boundaryInterval S T x) := by
    rintro ⟨m | m, b⟩ <;> simp [k, boundaryInterval]
  have hstep : ∀ {u v}, (IntervalStep h.seamOf u v → IntervalStep h'.seamOf (φ u) (φ v)) ∧
      (IntervalStep h'.seamOf (φ u) (φ v) → IntervalStep h.seamOf u v) := fun {u v} => by
    refine ⟨fun ⟨x, e, e'⟩ => ⟨k x, ?_, ?_⟩, fun ⟨y, e, e'⟩ => ?_⟩
    · rw [← hside, e]
    · rw [hint, ← hside, e']
    · obtain ⟨x, rfl⟩ := hk.2 y
      rw [← hside] at e
      rw [hint, ← hside] at e'
      exact ⟨x, hφ.1 e, hφ.1 e'⟩
  have hgen : ∀ a b, EqvGen (fun u v => IntervalStep h'.seamOf u v ∨ link' u v) (φ a) (φ b) ↔
      EqvGen (fun u v => IntervalStep h.seamOf u v ∨ link u v) a b := by
    refine fun a b => ⟨fun e => ?_, fun e => ?_⟩
    · obtain ⟨g, hg, hg'⟩ := Function.bijective_iff_has_inverse.1 hφ
      suffices H : ∀ u v, EqvGen (fun u v => IntervalStep h'.seamOf u v ∨ link' u v) u v →
          EqvGen (fun u v => IntervalStep h.seamOf u v ∨ link u v) (g u) (g v) by
        simpa only [hg a, hg b] using H _ _ e
      intro u v huv
      induction huv with
      | rel u v huv =>
        obtain ⟨c, rfl⟩ := hφ.2 u
        obtain ⟨d, rfl⟩ := hφ.2 v
        rw [hg, hg]
        rcases huv with huv | huv
        · exact .rel _ _ (.inl (hstep.2 huv))
        · exact .symm _ _ (.rel _ _ (.inr ((hlink c d).1 huv)))
      | refl u => exact .refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'
    · induction e with
      | rel u v huv =>
        rcases huv with huv | huv
        · exact .rel _ _ (.inl (hstep.1 huv))
        · exact .symm _ _ (.rel _ _ (.inr ((hlink v u).2 huv)))
      | refl u => exact .refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'
  have hcurve : ∀ a b, boundaryCurve h'.seamOf (φ a) = boundaryCurve h'.seamOf (φ b) ↔
      boundaryCurve h.seamOf a = boundaryCurve h.seamOf b := fun a b => by
    rw [boundaryCurve_eq_iff, boundaryCurve_eq_iff]
    exact eqvGen_intervalStep_iff hφ.1 hside hint fun y _ _ => hk.2 y
  have hpiece : ∀ a, linkPiece h'.seamOf link' (φ a) = (linkPiece h.seamOf link a).image φ := by
    intro a
    ext c
    obtain ⟨c, rfl⟩ := hφ.2 c
    simp only [hφ.1.mem_finset_image, linkPiece, Finset.mem_filter, Finset.mem_univ, true_and,
      hgen]
  have huniv : Finset.univ.image (linkPiece h'.seamOf link') =
      (Finset.univ.image (linkPiece h.seamOf link)).image (Finset.image φ) := by
    conv_lhs => rw [← Finset.image_univ_of_surjective hφ.2]
    simp only [Finset.image_image, Function.comp_def, hpiece]
  show Multiset.map _ (Multiset.map _ (Multiset.map _ _)) = Multiset.map _ _
  rw [huniv, Finset.image_val_of_injOn ((Finset.image_injective hφ.1).injOn)]
  refine ((Multiset.map_map _ _ _).trans ((Multiset.map_map _ _ _).trans ?_)).trans
    (Multiset.map_map _ _ _).symm
  refine Multiset.map_congr rfl fun q _ => ?_
  have hq : ∀ c, linkPiece h'.seamOf link' (φ c) = q.image φ ↔ linkPiece h.seamOf link c = q :=
    fun c => by rw [hpiece, (Finset.image_injective hφ.1).eq_iff]
  have hfil : (Finset.univ.filter fun c => linkPiece h'.seamOf link' c = q.image φ) =
      (Finset.univ.filter fun c => linkPiece h.seamOf link c = q).image φ := by
    ext c
    obtain ⟨c, rfl⟩ := hφ.2 c
    simp [hφ.1.mem_finset_image, hq]
  refine ComponentData.ext ?_ ?_ rfl
  · refine Eq.trans (Finset.ext fun c => ?_) hfil.symm
    show c ∈ Finset.image _ (Finset.image _ _) ↔ _
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
      exact Finset.mem_image.2 ⟨v, hv, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hc
      exact Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨v, hv, rfl⟩, rfl⟩
  · show (4 * (2 - (_ : ℤ)) - _) = 4 * (2 - (_ : ℤ)) - _
    rw [hfil]
    have hcard : ∀ s : Finset (SurfaceAtom S T (PairingSeam S T)),
        (s.image (boundaryCurve h.seamOf)).card = (s.image (boundaryCurve h'.seamOf ∘ φ)).card :=
      fun s => card_image_eq_card_image fun a b => (hcurve a b).symm
    refine congrArg₂ (fun m n : ℕ => 4 * (2 - (m : ℤ)) - n) ?_ ?_
    · convert (hcard _).trans (congrArg Finset.card Finset.image_image.symm)
    · refine Finset.card_bijective k hk fun x => ?_
      simp [← hside, hq]

end links

variable {D D' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)} {R : Type} [CommRing R] {ω : Rˣ}
  {mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}
  {mate' : StateMark D' B' ⊕ StateMark D B → StateMark D' B' ⊕ StateMark D B}
  {join : EndPoint D D' → EndPoint D D' → Prop} {join' : EndPoint D' D → EndPoint D' D → Prop}

/-- An upside-down surface between two states is the surface with the ends exchanged. -/
theorem isHomeomorphic_reverse_stateSurface
    (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate)
    (h' : IsSeamPairing (S := disorientedSmoothing D' B') (T := disorientedSmoothing D B) mate')
    (hm : ∀ m, mate' m.swap = (mate m).swap) (hj : ∀ z z', join' z z' ↔ join z'.swap z.swap) :
    (stateSurface h join).reverse.IsHomeomorphic (stateSurface h' join') := by
  refine isHomeomorphic_reverse_ofLinks h h' hm fun u v => ?_
  have hend : ∀ a, renameSeams (reverseSeam h h' hm) (swapAtom (endAtom B B' h.seamOf a)) =
      endAtom B' B h'.seamOf a.swap := by
    rintro ((a | ⟨m, b⟩) | (a | ⟨m, b⟩))
    · rfl
    · exact congrArg (fun z => inr (inr (z, b))) (reverseSeam_seamOf h h' hm (inl m))
    · rfl
    · exact congrArg (fun z => inr (inr (z, b))) (reverseSeam_seamOf h h' hm (inr m))
  have hinj : Function.Injective fun u =>
      renameSeams (reverseSeam h h' hm) (swapAtom (S := disorientedSmoothing D B)
        (T := disorientedSmoothing D' B') u) := by
    rintro (a | a | a) (a' | a' | a') e <;> simp [renameSeams, swapAtom] at e <;>
      first | (subst e; rfl) | exact congrArg (inr ∘ inr) ((reverseSeam h h' hm).injective.prodMap
          Function.injective_id e)
  have hlies : ∀ p a, EndLiesOn B B' p a ↔ EndLiesOn B' B p.swap a.swap := by
    rintro (p | p) (a | a) <;> exact Iff.rfl
  constructor
  · rintro ⟨p, q, a, b, hpq, hp, hq, ha, hb⟩
    refine ⟨q.swap, p.swap, b.swap, a.swap, (hj p q).1 hpq, ?_, ?_, hinj ?_, hinj ?_⟩
    · rw [hlies, swap_swap, swap_swap]; exact hq
    · rw [hlies, swap_swap, swap_swap]; exact hp
    · show renameSeams _ (swapAtom _) = _; rw [hend, swap_swap]; exact hb
    · show renameSeams _ (swapAtom _) = _; rw [hend, swap_swap]; exact ha
  · rintro ⟨p, q, a, b, hpq, hp, hq, ha, hb⟩
    refine ⟨q.swap, p.swap, b.swap, a.swap, (hj _ _).2 (by simpa using hpq), (hlies _ _).1 hq,
      (hlies _ _).1 hp, ?_, ?_⟩
    · exact (hend b).symm.trans (congrArg (fun u => renameSeams _ (swapAtom u)) hb)
    · exact (hend a).symm.trans (congrArg (fun u => renameSeams _ (swapAtom u)) ha)

/-- The morphism of an upside-down surface between two states. -/
theorem ofSurface_reverse_stateSurface
    (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate)
    (hf : (stateSurface h join).reverse.IsUndotted) :
    (UndottedDisorientedCob.ofSurface (stateSurface h join).reverse hf : StateHom R ω B' B) =
      stateHom R ω h.swap fun z z' => join z'.swap z.swap :=
  Subtype.ext (congrArg (fun Y => DisorientedLocalCob.ofCombination (Finsupp.single Y 1))
    (DottedDisorientedCobordism.mk_eq_mk_iff.2 (isHomeomorphic_reverse_stateSurface h h.swap
      (fun m => congrArg (fun o => (mate o).swap) (swap_swap m)) fun _ _ => Iff.rfl)))

/-- Upside down the Euler characteristic is the same. -/
theorem eulerChar_stateSurface_swap
    (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate)
    (join : EndPoint D D' → EndPoint D D' → Prop) :
    (stateSurface h.swap fun z z' => join z'.swap z.swap).eulerChar =
      (stateSurface h join).eulerChar :=
  (isHomeomorphic_reverse_stateSurface h h.swap
    (fun m => congrArg (fun o => (mate o).swap) (swap_swap m))
    fun _ _ => Iff.rfl).eulerChar_eq.symm.trans (by
      simp [DisorientedSurface.eulerChar, DisorientedSurface.reverse, Function.comp_def])

end Canon.ClarkMorrisonWalker
