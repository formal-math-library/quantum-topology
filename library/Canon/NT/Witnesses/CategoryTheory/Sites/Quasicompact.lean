import Canon.CategoryTheory.Sites.Quasicompact
import Canon.CategoryTheory.Sites.Quasicompact.Sanity

namespace NT.Witnesses.CategoryTheory.Sites.Quasicompact

open _root_.CategoryTheory

/-- The two-point set `Bool`, an object of the topos of sets `Type`, is qcqs: it is quasicompact,
being finite, and every set is quasiseparated (Scholze–Weinstein §10.3, p. 79). Catalogue: nt-def-quasicompact-quasiseparated-object -/
theorem isQcqs_bool : IsQcqs Bool :=
  (SitesQuasicompactSanity.isQcqs_types_iff_finite Bool).2 inferInstance

end NT.Witnesses.CategoryTheory.Sites.Quasicompact

