import Canon.Models.CoherentNerve.CompRange
import Canon.Models.CoherentNerve.Glue

universe u

namespace Canon.Models.CoherentNerve

open CategoryTheory SimplicialCategory SSet MonoidalCategory Simplicial

variable {J : Type u} [LinearOrder J]

/-- A chain of paths from `a` to `c` through `b`, split at `b`. -/
def splitAt (a c b : SimplicialThickening J) :
    (pathsThrough a c b.as : SSet.{u}) ⟶ sHom a b ⊗ sHom b c where
  app _ := TypeCat.ofHom fun x => (chainBefore b x.1 x.2, chainAfter b x.1 x.2)
  naturality _ _ _ := rfl

/-- Composing the two halves of a chain through `b` gives the chain back. -/
lemma eComp_chainBefore_chainAfter {a c : SimplicialThickening J} (b : SimplicialThickening J)
    {m : ℕ} (z : ComposableArrows (a ⟶ c) m) (hz : b.as ∈ (z.obj 0).I) :
    (eComp SSet a b c).app (Opposite.op ⦋m⦌) (chainBefore b z hz, chainAfter b z hz) = z := by
  refine CategoryTheory.Functor.ext (fun k => SimplicialThickening.Path.ext ?_)
    (fun _ _ _ => pathHom_ext _ _)
  ext t
  change t ∈ ((z.obj k).I ∩ Set.Iic b.as) ∪ ((z.obj k).I ∩ Set.Ici b.as) ↔ t ∈ (z.obj k).I
  constructor
  · rintro (ht | ht)
    exacts [ht.1, ht.1]
  · intro ht
    rcases le_total t b.as with h | h
    exacts [Or.inl ⟨ht, h⟩, Or.inr ⟨ht, h⟩]

/-- Splitting at `b` and composing is the inclusion of the chains through `b`. -/
@[reassoc]
lemma splitAt_eComp (a c b : SimplicialThickening J) :
    splitAt a c b ≫ eComp SSet a b c = (pathsThrough a c b.as).ι :=
  subcomplex_hom_ext fun _ x => by
    simp only [NatTrans.comp_app]
    exact eComp_chainBefore_chainAfter b x.1 x.2

/-- A composite of paths passes through the middle vertex. -/
lemma mem_pathsThrough_eComp {a b c : SimplicialThickening J} {m : ℕ}
    (y : (sHom a b ⊗ sHom b c : SSet.{u}) _⦋m⦌) :
    (eComp SSet a b c).app _ y ∈ (pathsThrough a c b.as).obj _ :=
  Or.inl (y.1.obj 0).right

/-- Splitting a composite at the middle vertex gives back the two factors. -/
lemma splitAt_app_eComp {a b c : SimplicialThickening J} {m : ℕ}
    (y : (sHom a b ⊗ sHom b c : SSet.{u}) _⦋m⦌) :
    (splitAt a c b).app _ ⟨_, mem_pathsThrough_eComp y⟩ = y := by
  apply (mono_iff_injective ((eComp SSet a b c).app (Opposite.op ⦋m⦌))).1
  · have := mono_eComp a b c
    infer_instance
  · exact eComp_chainBefore_chainAfter b ((eComp SSet a b c).app _ y)
      (mem_pathsThrough_eComp y)

/-- Cutting the part from `b` on of a chain at a later `b'` is cutting the chain at `b'`. -/
lemma chainAfter_chainAfter {a c b b' : SimplicialThickening J} (hbb' : b.as ≤ b'.as) {m : ℕ}
    (z : ComposableArrows (a ⟶ c) m) (hz : b.as ∈ (z.obj 0).I)
    (hz' : b'.as ∈ ((chainAfter b z hz).obj 0).I) (hz'' : b'.as ∈ (z.obj 0).I) :
    chainAfter b' (chainAfter b z hz) hz' = chainAfter b' z hz'' := by
  refine CategoryTheory.Functor.ext (fun k => SimplicialThickening.Path.ext ?_)
    (fun _ _ _ => pathHom_ext _ _)
  ext t
  change t ∈ ((z.obj k).I ∩ Set.Ici b.as) ∩ Set.Ici b'.as ↔ t ∈ (z.obj k).I ∩ Set.Ici b'.as
  simp only [Set.mem_inter_iff, Set.mem_Ici]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hbb'.trans h.2⟩, h.2⟩⟩

/-- Cutting the part up to `b'` of a chain at an earlier `b` is cutting the chain at `b`. -/
lemma chainBefore_chainBefore {a c b b' : SimplicialThickening J} (hbb' : b.as ≤ b'.as)
    {m : ℕ} (z : ComposableArrows (a ⟶ c) m) (hz' : b'.as ∈ (z.obj 0).I)
    (hz : b.as ∈ ((chainBefore b' z hz').obj 0).I) (hz'' : b.as ∈ (z.obj 0).I) :
    chainBefore b (chainBefore b' z hz') hz = chainBefore b z hz'' := by
  refine CategoryTheory.Functor.ext (fun k => SimplicialThickening.Path.ext ?_)
    (fun _ _ _ => pathHom_ext _ _)
  ext t
  change t ∈ ((z.obj k).I ∩ Set.Iic b'.as) ∩ Set.Iic b.as ↔ t ∈ (z.obj k).I ∩ Set.Iic b.as
  simp only [Set.mem_inter_iff, Set.mem_Iic]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hbb'⟩, h.2⟩⟩

/-- The part of a chain between `b ≤ b'`, cut in either order. -/
lemma chainAfter_chainBefore {a c b b' : SimplicialThickening J} {m : ℕ}
    (z : ComposableArrows (a ⟶ c) m) (hz' : b'.as ∈ (z.obj 0).I)
    (hz : b.as ∈ ((chainBefore b' z hz').obj 0).I) (hz'' : b.as ∈ (z.obj 0).I)
    (hz''' : b'.as ∈ ((chainAfter b z hz'').obj 0).I) :
    chainAfter b (chainBefore b' z hz') hz = chainBefore b' (chainAfter b z hz'') hz''' := by
  refine CategoryTheory.Functor.ext (fun k => SimplicialThickening.Path.ext ?_)
    (fun _ _ _ => pathHom_ext _ _)
  ext t
  change t ∈ ((z.obj k).I ∩ Set.Iic b'.as) ∩ Set.Ici b.as ↔
    t ∈ ((z.obj k).I ∩ Set.Ici b.as) ∩ Set.Iic b'.as
  simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici]
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

end Canon.Models.CoherentNerve
